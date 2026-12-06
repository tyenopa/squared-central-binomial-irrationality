module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Polynomial.Basic

/-! Definitions only. Paper: private review draft v3, §§1–8.
The interpolation coefficients are chosen from the exact representation relation;
Construction.interpolation_exists_unique must establish existence and uniqueness.
Mathlib's padicValRat at zero is 0, unlike the paper's +∞ convention:
all valuation conclusions must explicitly separate zero or assert nonzero. -/
@[expose] public section

noncomputable section
open scoped BigOperators
open Polynomial Filter
namespace CentralBinomial

def t : ℚ := 1 / 16

def risingQ (a : ℚ) (k : ℕ) : ℚ := ∏ j ∈ Finset.range k, (a + j)
def a (m : ℕ) : ℚ := ((m.factorial : ℚ) / risingQ (3/2) m) ^ 2

def targetSum : ℝ := ∑' m : ℕ, ((Nat.centralBinom m : ℝ) ^ 2)⁻¹

def H (z : ℝ) : ℝ := ∑' m : ℕ, (a m : ℝ) * z ^ m
def thetaH (z : ℝ) : ℝ := ∑' m : ℕ, (m : ℝ) * a m * z ^ m

def D (n : ℕ) : Polynomial ℚ := ∏ k ∈ Finset.range n, (X - C (k : ℚ)) ^ 2
def P (n : ℕ) : Polynomial ℚ := ∏ k ∈ Finset.Icc (n+1) (3*n), (X - C (k : ℚ))
def N (n : ℕ) (i : Fin 2) : Polynomial ℚ :=
  if i = 0 then P n else (X - C (3*n+1 : ℚ)) * P n

def V (n j : ℕ) : Polynomial ℚ :=
  (∏ k ∈ Finset.range j, (X + C (1/2 : ℚ) - C (k : ℚ)) ^ 2) *
  ∏ k ∈ Finset.Ico j n, (X - C (k : ℚ)) ^ 2

abbrev Coeffs (n : ℕ) := (Fin (n+1) → ℚ) × (Fin (n+1) → ℚ)
def repPoly (n : ℕ) (bc : Coeffs n) : Polynomial ℚ :=
  ∑ j : Fin (n+1), (C (bc.1 j) + (X - C (j.val : ℚ)) * C (bc.2 j)) * V n j

def interp (n : ℕ) (i : Fin 2) : Coeffs n :=
  Classical.epsilon (fun bc => repPoly n bc = N n i)
def b (n : ℕ) (i : Fin 2) (j : ℕ) : ℚ :=
  if hj : j < n+1 then (interp n i).1 ⟨j,hj⟩ else 0
def c (n : ℕ) (i : Fin 2) (j : ℕ) : ℚ :=
  if hj : j < n+1 then (interp n i).2 ⟨j,hj⟩ else 0

def B (n : ℕ) (i : Fin 2) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n+1), C (b n i j) * X^j
def Cpoly (n : ℕ) (i : Fin 2) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n+1), C (c n i j) * X^j

def A (n : ℕ) (i : Fin 2) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n+1),
    C (- ∑ j ∈ Finset.range (k+1),
      (b n i j + (k-j : ℕ) * c n i j) * a (k-j)) * X^k

def betaPoly (n : ℕ) (i : Fin 2) : Polynomial ℚ := B n i - C (3/4) * Cpoly n i
def beta (n : ℕ) (i : Fin 2) : ℚ := (betaPoly n i).eval t
def alpha (n : ℕ) (i : Fin 2) : ℚ := (A n i).eval t - 4 * (Cpoly n i).eval t
def gamma (n : ℕ) (i : Fin 2) : ℚ := 15/4 * (Cpoly n i).eval t

def evalReal (p : Polynomial ℚ) (z : ℝ) : ℝ := p.eval₂ (Rat.castHom ℝ) z
def R (n : ℕ) (i : Fin 2) (z : ℝ) : ℝ :=
  evalReal (A n i) z + evalReal (B n i) z * H z + evalReal (Cpoly n i) z * thetaH z

def M (n : ℕ) : Polynomial ℚ := B n 1 * Cpoly n 0 - B n 0 * Cpoly n 1
def W (n : ℕ) : Polynomial ℚ := betaPoly n 1 * A n 0 - betaPoly n 0 * A n 1

def dClosed (n j : ℕ) : ℚ :=
  - (-1 : ℚ)^j * (Nat.choose (2*n) j : ℚ) *
  (((2*n).factorial : ℚ) / ((2*n+1-j).factorial : ℚ) *
   risingQ (3/2) (3*n-j) / risingQ (1/2) n ^ 3)^2

def g (m : ℕ) : ℚ := (m+3/4 : ℚ) * a m

def U (n : ℕ) : ℚ := beta n 1 * alpha n 0 - beta n 0 * alpha n 1
def Vstar (n : ℕ) : ℚ := beta n 1 * gamma n 0 - beta n 0 * gamma n 1
def L (n : ℕ) : ℝ := (U n : ℝ) + Vstar n * targetSum
def e (n : ℕ) : ℕ := Nat.lcm (U n).den (Vstar n).den

def Xapprox (n : ℕ) : ℚ := - U n / Vstar n
def digitSum (n : ℕ) : ℕ := (Nat.digits 2 n).sum

def ell (n : ℕ) : ℕ := Nat.log 2 (4*n+1) + 1

def oddBand (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (2*n+1)).filter (fun p => p.Prime ∧ Odd (2*n/p)), Real.log p

def factorialLog (x : ℝ) : ℝ := Real.log (Nat.factorial ⌊x⌋₊)
def E (x : ℝ) : ℝ := factorialLog x - factorialLog (x/2) - factorialLog (x/3) -
  factorialLog (x/5) + factorialLog (x/30)
def weight (u : ℝ) : ℤ := ⌊u⌋ - ⌊u/2⌋ - ⌊u/3⌋ - ⌊u/5⌋ + ⌊u/30⌋
def chebA : ℝ := Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30
def cstar : ℝ := 90 * chebA / 77

def f (x : ℝ) : ℝ := (3-x)*Real.log (3-x) - 3*(1-x)*Real.log (1-x) - 2*x*Real.log x
def bq (q : ℝ) : ℝ := sSup ((fun x : ℝ => f x - x*Real.log q) '' Set.Icc 0 1)
def bstar : ℝ := 3 * Real.log (23/7)
def phistar : ℝ := 6 * Real.log (33/49) - 3 * Real.log 16
def rho : ℝ := 35937 / 38416
def eta : ℝ := 4*cstar + 4*Real.log 2 + bstar + phistar

def Phi (q x : ℝ) : ℝ := 3*(x-1)*Real.log (x-1) - (x-3)*Real.log (x-3) -
  2*x*Real.log x - x*Real.log q

/-- Exact K of §6: j selects which roots are on either side of the vertical line. -/
def Kij (n j : ℕ) (i : Fin 2) (z : ℂ) : ℂ :=
  (N n i).eval₂ (Rat.castHom ℂ) z /
    ((∏ k ∈ Finset.Ico j n, (z-k)^2) *
      ∏ k ∈ Finset.range (j+1), (z+1/2-k)^2)
def lineA (j : ℕ) : ℝ := j - 1/4
def uInf (i : Fin 2) : ℝ := if i = 0 then 0 else 1
def vInf (n j : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then 1 else -3*(n : ℝ)^2 - 5*n + j - 2
def Jreal (n j : ℕ) (i : Fin 2) (y : ℝ) : ℝ :=
  ((Complex.I*y) * Kij n j i (lineA j + Complex.I*y) - uInf i).re

def partialBeta (n j : ℕ) (i : Fin 2) : ℚ :=
  ∑ k ∈ Finset.range (j+1), (b n i k - 3/4 * c n i k)

end CentralBinomial
