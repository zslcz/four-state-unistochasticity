"""Generate the replayable real-algebra certificate for the central nonsymmetric ray."""
from math import comb, lcm
from pathlib import Path
from certify_open_set import Q,certificate


HEADER="""import GeneralSigns

/- Generated rational data; use python/make_lean_certificate.py to regenerate.
   The ring tactic rederives every identity from the sixteen original entries. -/
noncomputable section
namespace FourState.Ray
open FourState

def homogeneous (u v : ℝ) : List ℕ → ℝ
  | [] => 0
  | i::is => (i:ℝ)*v^is.length + u*homogeneous u v is

theorem homogeneousNonnegative (u v : ℝ) (hu : 0≤u) (hv : 0≤v) (l : List ℕ) :
    0≤homogeneous u v l := by
  induction l with
  | nil => exact le_rfl
  | cons i is ih =>
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv _)) (mul_nonneg hu ih)

structure Data where
  x : ℝ
  u : ℝ
  left12 : ℝ
  left34 : ℝ
  right12 : ℝ
  right34 : ℝ
  negativeF : ℝ

def ray (t : ℝ) : Data :=
  let b := fun (n:ℝ) => (1-t)/4+t*n/441
  let l1 := b 116 * b 169
  let l2 := b 113 * b 100
  let l3 := b 68 * b 136
  let l4 := b 144 * b 36
  let h1 := b 8 * b 148
  let h2 := b 212 * b 16
  let h3 := b 185 * b 52
  let h4 := b 36 * b 225
  let x := (1-t)/8+t/40
  let u := x+h1+h2-l1-l2+(b 116*b 113+b 169*b 100-b 8*b 212-b 148*b 16)
  let a := tri x l1 l2
  let d := tri x l3 l4
  let e := tri u h1 h2
  let f := tri u h3 h4
  let c := -(x+l1-l2)*(x+l3-l4)*u+(u+h1-h2)*(u+h3-h4)*x+
      2*x*u*(b 116*b 68+b 169*b 136-b 8*b 185-b 148*b 52)
  ⟨x,u,a,d,e,f,-eliminant c (u^2*a*d) (x^2*e*f)⟩
"""


def main():
    out=[HEADER]
    fields=("x","u","left12","left34","right12","right34","negativeF")
    for field,group in zip(fields,certificate(Q(0))):
        vals=[v.lo for v in group]
        assert all(v.lo==v.hi for v in group)
        denom=lcm(*(v.denominator for v in vals))
        coeff=[(int(denom*v)-1)*comb(len(vals)-1,i) for i,v in enumerate(vals)]
        assert min(coeff)>=0
        prefix="t^4*" if field=="negativeF" else ""
        out.append(f"""def coeff_{field} : List ℕ := {coeff}
theorem identity_{field} (t : ℝ) :
    {denom}*(ray t).{field} = {prefix}(1+homogeneous t (1-t) coeff_{field}) := by
  norm_num [coeff_{field},ray,tri,eliminant,homogeneous]
  ring

theorem positive_{field} (t : ℝ) (ht : 0<t) (ht1 : t≤1) : 0<(ray t).{field} := by
  have h := homogeneousNonnegative t (1-t) ht.le (sub_nonneg.mpr ht1) coeff_{field}
  have hh := identity_{field} t
""")
        if prefix:
            out.append("  have hp : 0<t^4*(1+homogeneous t (1-t) coeff_negativeF) :=\n"+
                       "    mul_pos (pow_pos ht _) (by linarith)\n  linarith only [hh,hp]\n")
        else:
            out.append("  linarith only [h,hh]\n")
    out.append("theorem strictCertificate (t : ℝ) (h : 0<t) (k : t≤1) :\n    "+
        " ∧ ".join("0<(ray t)."+f for f in fields)+" :=\n  ⟨"+
        ", ".join("positive_"+f+" t h k" for f in fields)+"⟩\n"+
        "#print axioms strictCertificate\nend FourState.Ray\n")
    target=Path(__file__).resolve().parents[1]/"lean"/"RayCertificate.lean"
    target.write_text("\n".join(out),encoding="utf-8")


if __name__=="__main__":
    main()
