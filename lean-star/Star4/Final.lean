import Star4.Compare

noncomputable section
namespace Star4
open Sym

/-- A nearest-point witness would simultaneously force μ+L > 0 from the
radial derivative and μ+L ≤ 0 from the three secants. -/
theorem Oriented.impossible {B R : Table} {z : Plane} {a : ℝ}
    (h : Oriented B R z a) : False := by
  obtain ⟨r,v,hr,hv⟩ := h.kernels
  obtain ⟨hb,α,ha,he,hl,hg⟩ := h.multiplier hr hv
  have hw := (h.model hr hv).weak_coordinates ha hl hg
  have hfit : joint (Plus B z) (Minus B z) (fCol B) (gCol B) 1 0 := h.witness.fits
  have hc := center_data hfit
  have hp := positive_multiplier (B:=Minus B z) (g:=gCol B) hr hc.1 hc.2.1 hw
  let t := Real.sqrt α
  have ht : t ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have ht2 : t^2=α := Real.sq_sqrt hp.le
  have hn := normalized_difference ht2 hl
  have hd := scaled_norm hr hv ht2 hn
  have hw' := contact_weak hr hv ht2 hd hw
  have hm := h.witness.marked
  have hs := radial_positive hb hm.toContact.toward he (balance hm hr hv) ht2 hd
  exact finish h.spec hv.pd h.witness.barrier hv.act ht hn hw' hs

/-- The entrywise formulation, including the boundary of the bistochastic polytope. -/
theorem unistochastic_star : UnitaryTarget := by
  by_contra hn
  obtain ⟨_,_,_,_,h⟩ := oriented_failure.mp hn
  exact h.impossible

/-- The set of squared moduli of order-four unitaries is star-shaped at J. -/
theorem feasible_star : Star := target_iff.mp unistochastic_star

#print axioms Oriented.impossible
#print axioms unistochastic_star
#print axioms feasible_star
end Star4
