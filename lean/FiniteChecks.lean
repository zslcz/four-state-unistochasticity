import Lean

/- Executable, kernel-reduced certificates. Coordinates are Gaussian integer
   numerators, with one positive common denominator. No external arithmetic oracle. -/
namespace FourState.FiniteChecks

abbrev I4 := Fin 4
def walsh (i j : I4) : Int :=
  if ((i.val % 2)*(j.val % 2) + (i.val / 2)*(j.val / 2)) % 2 = 0 then 1 else -1
def v (i : I4) : Int := #[1,2,3,5][i.val]!
def sum4 (f : I4 → Int) := f 0 + f 1 + f 2 + f 3
def orth (i j : I4) : Int := 39*walsh i j - 2*v i*sum4 (fun k => v k*walsh k j)
def re (i j : I4) : Int := 3*orth i j
def im (i j : I4) : Int := 4*39*walsh i j

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

theorem reflection_rows :
    ∀ i j : I4, sum4 (fun k => orth i k * orth j k) = if i=j then (78:Int)^2 else 0 := by
  decide

theorem mixed_unitary_rows :
    ∀ i j : I4,
      (sum4 (fun k => re i k * re j k + im i k * im j k) = if i=j then (390:Int)^2 else 0) ∧
      sum4 (fun k => im i k * re j k - re i k * im j k) = 0 := by
  decide

theorem exact_probabilities :
    ∀ i j : I4, (re i j)^2 + (im i j)^2 = 9*(orth i j)^2 + 16*39^2 := by
  decide

def fourCollision (b : Fin 16) : Int :=
  let val := fun (i : Nat) => (if (b.val / 2^(i%4))%2 = 0 then (1:Int) else -1) *
                               (if (i/4)%2 = 0 then (1:Int) else -1)
  let corr := sum4 (fun i => val i.val * val (i.val+1))
  16+2*corr^2

theorem four_cycle_max :
    (∀ b : Fin 16, fourCollision b ≤ 24) ∧ fourCollision 0 = 24 := by decide

#print axioms reflection_rows
#print axioms mixed_unitary_rows
#print axioms exact_probabilities
#print axioms four_cycle_max
end FourState.FiniteChecks
