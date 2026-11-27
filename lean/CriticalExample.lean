import FiniteChecks

namespace FourState.CriticalExample
open FourState.FiniteChecks (I4 sum4)

-- The integer arrays are 135 times the real and imaginary components of U.
def tab (a : Array (Array Int)) (i j : I4) : Int := a[i.val]![j.val]!
def re := tab #[#[35,-80,54,-30],#[120,15,0,36],#[-10,100,54,-3],#[-50,-40,27,66]]
def im := tab #[#[0,0,-40,72],#[0,0,48,0],#[0,0,-4,72],#[0,0,88,36]]
def n := tab #[#[64,35,0,0],#[14,-140,0,0],#[224,28,0,0],#[0,0,0,0]]
def s := tab #[#[0,-3,4,0],#[-3,0,3,0],#[4,3,0,0],#[0,0,0,0]]
def mass (i j : I4) := (re i j)^2+(im i j)^2
def m : Int := 18225
def act (a : I4 → I4 → Int) (i j : I4) := sum4 (fun k => s i k * a k j)
set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

theorem unitaryRows : ∀ i k : I4,
    (sum4 (fun j => re i j*re k j+im i j*im k j)=if i=k then m else 0) ∧
    sum4 (fun j => im i j*re k j-re i j*im k j)=0 := by decide

theorem normalAnnihilates : ∀ i k : I4,
    sum4 (fun j => (n i j-n k j)*(re k j*re i j+im k j*im i j))=0 ∧
    sum4 (fun j => (n i j-n k j)*(im k j*re i j-re k j*im i j))=0 := by decide

theorem kernelDirection : ∀ i j : I4, -act im i j*re i j+act re i j*im i j=0 := by decide

def pNum := sum4 (fun i => sum4 (fun j => n i j*(4*mass i j-m)))
def qNum := 2*sum4 (fun i => sum4 (fun j => n i j*((act im i j)^2+
  (act re i j)^2-act (act re) i j*re i j-act (act im) i j*im i j)))

theorem wrongSign : pNum*108= -1483*(4*m) ∧ qNum*27= -6850*m ∧ 0<pNum*qNum := by decide

-- After interchanging the second and third columns, multiply all length
-- squares (including x,u and the Gram offsets) by the common factor 16*m^2.
def l (i : I4) := 16*mass i 0*mass i 2
def h (i : I4) := 16*mass i 1*mass i 3
def offset (i j : I4) := 8*(mass i 0*mass j 0+mass i 2*mass j 2-
                             mass i 1*mass j 1-mass i 3*mass j 3)
def x := m^2
def u := x+h 0+h 1-l 0-l 1+2*offset 0 1
def tri (y a b : Int) := 4*y*a-(y+a-b)^2
def a1 := tri x (l 0) (l 1)
def a2 := tri x (l 2) (l 3)
def b1 := tri u (h 0) (h 1)
def b2 := tri u (h 2) (h 3)
def c := -(x+l 0-l 1)*(x+l 2-l 3)*u+(u+h 0-h 1)*(u+h 2-h 3)*x+4*x*u*offset 0 2
def left := u^2*a1*a2
def right := x^2*b1*b2

theorem strictInteriorWitness : 0<x ∧ 0<u ∧ 0<a1 ∧ 0<a2 ∧ 0<b1 ∧ 0<b2 ∧
    0<4*left*right-(c^2-left-right)^2 := by decide

#print axioms unitaryRows
#print axioms normalAnnihilates
#print axioms kernelDirection
#print axioms wrongSign
#print axioms strictInteriorWitness
end FourState.CriticalExample
