using SparseArrays
using StateSelection
import StateSelection.bareiss: bareiss!, find_pivot_col, bareiss_update!, swaprows!
import Base: swapcols!

function det_bareiss!(M)
    parity = 1
    _swaprows!(M, i, j) = (i != j && (parity = -parity); swaprows!(M, i, j))
    _swapcols!(M, i, j) = (i != j && (parity = -parity); swapcols!(M, i, j))
    # We only look at the last entry, so we don't care that the sub-diagonals are
    # garbage.
    zero!(M, i, j) = nothing
    rank = bareiss!(M, (_swapcols!, _swaprows!, bareiss_update!, zero!);
        find_pivot = find_pivot_col)
    return parity * M[end, end]
end

@testset "bareiss tests" begin
    # copy gives a dense matrix
    @testset "bareiss tests: $T" for T in (copy, sparse)
        # matrix determinant pairs
        for (M, d) in ((BigInt[9 1 8 0; 0 0 8 7; 7 6 8 3; 2 9 7 7], -1),
            (BigInt[1 big(2)^65+1; 3 4], 4 - 3 * (big(2)^65 + 1)))
            # test that the determinant was correctly computed
            @test det_bareiss!(T(M)) == d
        end
    end

    @testset "prime bareiss" begin
        let M = reshape([2, 3, 5, 7, 11, 13, 17, 19, 23], 3, 3)
            morig = StateSelection.SparseMatrixCLIL(M)
            m = copy(morig)
            # Primarily we care about that this does not throw, but it does also have full rank,
            # so let's test that
           @test StateSelection.do_bareiss!(
               m, morig, [true for i in 1:3], [true for i in 1:3])[1:3] ==
                 (3, 3, 3)
       end
    end

    @testset "integer overflow restarts in BigInt" begin
        masks(n) = fill(true, n)
        function factor_pair(A::Matrix{Int})
            n = size(A, 2)
            mint = StateSelection.SparseMatrixCLIL(A)
            mold = copy(mint)
            mbig = convert(StateSelection.SparseMatrixCLIL{BigInt, Int}, copy(mint))
            bigmold = copy(mbig)
            rank_int = StateSelection.do_bareiss!(mint, mold, masks(n), masks(n))
            rank_big = StateSelection.do_bareiss!(mbig, bigmold, masks(n), masks(n))
            return (; mint, mold, mbig, bigmold, rank_int, rank_big)
        end

        # No overflow: coefficients stay exactly the Bareiss minors. In particular
        # a row is not divided by its gcd on this path.
        small = factor_pair(Int[2 4 0; 0 2 6; 0 0 2])
        @test small.rank_int == small.rank_big
        @test small.mint.nzrows == small.mbig.nzrows
        @test small.mint.row_cols == small.mbig.row_cols
        @test small.mint.row_vals == [Int.(row) for row in small.mbig.row_vals]
        @test any(row -> any(c -> abs(c) > 1, row), small.mint.row_vals)
        @test small.mold.nzrows == small.bigmold.nzrows
        @test small.mold.row_cols == small.bigmold.row_cols
        @test small.mold.row_vals == [Int.(row) for row in small.bigmold.row_vals]

        # `2^40 * 2^40` overflows `Int` during elimination. The exact minors do not
        # all fit in `Int`, but each row does after dividing out its gcd.
        # https://github.com/JuliaComputing/StateSelection.jl/issues/172
        p = Int(2)^40
        wide = factor_pair([p p 1; p + 1 p 0; 1 0 p])
        @test wide.rank_int == wide.rank_big
        @test wide.rank_int[1:3] == (3, 3, 3)
        @test wide.mint.nzrows == wide.mbig.nzrows
        @test wide.mint.row_cols == wide.mbig.row_cols
        @test any(row -> any(c -> c > typemax(Int), row), wide.mbig.row_vals)
        for (irow, brow) in zip(wide.mint.row_vals, wide.mbig.row_vals)
            d = foldl(gcd, brow)
            @test BigInt.(irow) == div.(brow, d)
        end
        @test wide.mold.row_cols == wide.bigmold.row_cols
        @test wide.mold.row_vals == [Int.(row) for row in wide.bigmold.row_vals]

        # Still too large after the gcd. The inputs are restored.
        A = [p 1 1 1; 1 p 1 0; 1 0 p 1; 0 1 1 p]
        M = StateSelection.SparseMatrixCLIL(A)
        Mold = copy(M)
        before = copy(M)
        before_mold = copy(Mold)
        @test_throws ErrorException StateSelection.do_bareiss!(M, Mold, masks(4), masks(4))
        @test M.nzrows == before.nzrows
        @test M.row_cols == before.row_cols
        @test M.row_vals == before.row_vals
        @test Mold.nzrows == before_mold.nzrows
        @test Mold.row_cols == before_mold.row_cols
        @test Mold.row_vals == before_mold.row_vals
    end
end
