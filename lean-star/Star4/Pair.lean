import Star4.Normal
open Set
noncomputable section
namespace Star4
set_option maxHeartbeats 1000000

def cols (p : Equiv.Perm I) (B : Table) : Table := fun i j => B i (p j)
def partner : I → I := ![1,0,3,2]
def sync (B : Table) : Table := fun i j => (B i (partner j) - B i j)/2
def gamma (R B : Table) := frob R (sync B)

lemma cols_mem (p : Equiv.Perm I) {B : Table} (hb : B ∈ feasible) :
    cols p B ∈ feasible := by
  obtain ⟨U,hU,rfl⟩ := hb
  refine ⟨fun i j => U i (p j),?_,rfl⟩
  intro j k
  simpa only [p.injective.eq_iff] using (show Ortho U from hU) (p j) (p k)

lemma cols_frob (p : Equiv.Perm I) (R B : Table) :
    frob (cols p R) (cols p B) = frob R B := by
  apply Finset.sum_congr rfl
  intro i _
  exact Equiv.sum_comp p (fun j => R i j * B i j)

lemma Contact.permute (p : Equiv.Perm I) {B R : Table} (h : Contact B R) :
    Contact (cols p B) (cols p R) := by
  refine ⟨cols_mem p h.member,(fun i j => h.pos i (p j)),?_,?_⟩
  · change 0 < frob (cols p R) (cols p (J-B))
    rw [cols_frob]
    exact h.toward
  · intro C hC
    have he : C=cols p (cols p.symm C) := by
      funext i j
      simp [cols]
    rw [he]
    let E := R-(cols p.symm C-B)
    change frob (cols p R) (cols p R) ≤ frob (cols p E) (cols p E)
    rw [cols_frob,cols_frob]
    exact h.nearest _ (cols_mem p.symm hC)

private def move (p : Equiv.Perm I) (B : Table) : Table := cols p.symm (sync (cols p B))
private def p₁ : Equiv.Perm I := Equiv.refl I
private def p₂ : Equiv.Perm I := Equiv.swap 1 2
private def p₃ : Equiv.Perm I := Equiv.swap 1 3

private lemma sum_moves {B : Table} (hb : B ∈ feasible) :
    move p₁ B + move p₂ B + move p₃ B = (2:ℝ) • (J-B) := by
  funext i j
  have h := row_norm hb i
  rw [Fin.sum_univ_four] at h
  let m := fun (p : Equiv.Perm I) (l : I) => p (partner (p.symm l))
  have help (p : Equiv.Perm I) : move p B i j = (B i (m p j) - B i j)/2 := by
    simp [move,cols,sync,m]
  simp only [Pi.add_apply,help,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,J]
  have m1 : m p₁=(![1,0,3,2] : I → I) := by decide
  have m2 : m p₂=(![2,3,0,1] : I → I) := by decide
  have m3 : m p₃=(![3,2,1,0] : I → I) := by decide
  rw [m1,m2,m3]
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := (show ∀ k : I, k=0 ∨ k=1 ∨ k=2 ∨ k=3 by decide) j
  rcases hj with rfl|rfl|rfl|rfl <;> norm_num <;> linarith only [h]

private lemma project (R B : Table) (p : Equiv.Perm I) :
    frob R (move p B) = gamma (cols p R) (cols p B) := by
  rw [← cols_frob p R (move p B)]
  have e : cols p (move p B) = sync (cols p B) := by
    funext i j
    simp [cols,move]
  rw [e]
  rfl

structure Marked (B R : Table) : Prop where
  toContact : Contact B R
  good : 0 < gamma R B

theorem mark {B R : Table} (h : Contact B R) : ∃ C S, Marked C S := by
  have hsum := congrArg (frob R) (sum_moves h.member)
  rw [frob_sum,frob_sum,frob_scale,project,project,project] at hsum
  by_cases h1 : 0 < gamma (cols p₁ R) (cols p₁ B)
  · exact ⟨_,_,h.permute p₁,h1⟩
  by_cases h2 : 0 < gamma (cols p₂ R) (cols p₂ B)
  · exact ⟨_,_,h.permute p₂,h2⟩
  exact ⟨_,_,h.permute p₃,by linarith only [hsum,h.toward,le_of_not_gt h1,le_of_not_gt h2]⟩

def shrink (B : Table) (u : ℝ) : Table := B + (1-u) • sync B

theorem Marked.forbidden {B R : Table} (h : Marked B R) :
    ∃ a ∈ Ico (0:ℝ) 1, ∀ u ∈ Ioo a 1, shrink B u ∉ feasible := by
  obtain ⟨δ,hd,he⟩ := h.toContact.excludes (V:=sync B) h.good
  refine ⟨max 0 (1-δ),⟨le_max_left _ _,max_lt zero_lt_one (by linarith)⟩,?_⟩
  intro u hu
  exact he (1-u) ⟨sub_pos.mpr hu.2,by linarith only [(max_lt_iff.mp hu.1).2]⟩

theorem failure_iff_marked : (¬ UnitaryTarget) ↔ ∃ B R, Marked B R := by
  rw [failure_iff_contact]
  exact ⟨by rintro ⟨_,_,h⟩; exact mark h, by rintro ⟨B,R,h⟩; exact ⟨B,R,h.toContact⟩⟩

#print axioms failure_iff_marked
#print axioms Marked.forbidden
end Star4
