import Star4.Final
open ComplexConjugate

/-- Star-shapedness of the unistochastic set of order four at the flat matrix.
Only the input column orthonormality and the two bounds on t are assumed. -/
theorem four_by_four_star (U : Fin 4 → Fin 4 → ℂ)
    (hu : ∀ j k, ∑ i, U i j * conj (U i k) = if j=k then 1 else 0)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ V : Fin 4 → Fin 4 → ℂ,
      (∀ j k, ∑ i, V i j * conj (V i k) = if j=k then 1 else 0) ∧
      ∀ i j, Complex.normSq (V i j) = (1-t)/4+t*Complex.normSq (U i j) :=
  Star4.unistochastic_star U hu t ht ht'

#check four_by_four_star
#print axioms four_by_four_star
