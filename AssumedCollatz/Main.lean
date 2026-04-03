


























import AssumedCollatz.CycleElimination
import AssumedCollatz.OrbitDescent

namespace AssumedCollatz







theorem collatz_conjecture (hDensity : LowValuationDensityInput) : CollatzConjecture := by
  intro n hn hn_odd
  exact collatz_reaches_one_odd hDensity n hn hn_odd

end AssumedCollatz
