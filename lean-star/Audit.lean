import Star4
open scoped Matrix
open ComplexConjugate

/-! This second interface uses only Mathlib matrices, conjugate transpose,
the identity matrix, and the usual complex norm in its statement. -/

theorem star_matrix_four (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : Uᴴ * U = 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ V : Matrix (Fin 4) (Fin 4) ℂ, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      ∀ i j, ‖V i j‖ ^ 2 = (1-t)/4 + t * ‖U i j‖ ^ 2 := by
  have cols (W : Matrix (Fin 4) (Fin 4) ℂ) :
      Wᴴ * W = 1 ↔ ∀ j k, ∑ i, W i j * conj (W i k) = if j=k then 1 else 0 := by
    constructor
    · intro he j k
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M k j) he
      simpa only [Matrix.mul_apply,Matrix.one_apply,Matrix.conjTranspose_apply,
        Complex.star_def,eq_comm (a:=k) (b:=j),mul_comm] using h
    · intro he
      ext j k
      simpa only [Matrix.mul_apply,Matrix.one_apply,Matrix.conjTranspose_apply,
        Complex.star_def,eq_comm (a:=k) (b:=j),mul_comm] using he k j
  obtain ⟨V,hV,h⟩ := four_by_four_star U ((cols U).mp hU) t ht.1 ht.2
  have e : (Matrix.of V)ᴴ * (Matrix.of V) = 1 := (cols (Matrix.of V)).mpr hV
  refine ⟨Matrix.of V,e,Star4.reverse_inverse _ _ e,?_⟩
  intro i j
  simpa only [Matrix.of_apply,Complex.normSq_eq_norm_sq] using h i j

#check four_by_four_star
#print axioms four_by_four_star
#check star_matrix_four
#print axioms star_matrix_four
#print axioms Star4.feasible_star
