# A Boolean runtime condition throws only for a chart failure. Sparsity tracers
# may represent comparisons with a non-Bool condition; those do not execute checks.
# Pure tracers without primal isnan/isinf predicates require checks disabled.
function state_chart_condition(valid::Bool, det, time, name)
    valid || throw(ErrorException("state chart for $name singular at t=$time (determinant=$det)"))
    return true
end
state_chart_condition(valid, det, time, name) = true

function state_chart_regular(det::Real, time::Real, name::String, tolerance::Real)::Bool
    valid = ifelse(isnan(det), true, (abs(det) > tolerance) & !isinf(det))
    return state_chart_condition(valid,det,time,name)
end
