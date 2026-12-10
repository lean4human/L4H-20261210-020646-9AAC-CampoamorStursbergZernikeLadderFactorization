import Mathlib

open MvPolynomial
open scoped BigOperators

noncomputable def ZernikeLadderTarget.q (i : Fin 2) : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := LinearMap.mulLeft ℂ (X i)

noncomputable def ZernikeLadderTarget.p (i : Fin 2) : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := (-Complex.I) • (pderiv i).toLinearMap

noncomputable def ZernikeLadderTarget.dot : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := ZernikeLadderTarget.q 0 * ZernikeLadderTarget.p 0 + ZernikeLadderTarget.q 1 * ZernikeLadderTarget.p 1

noncomputable def ZernikeLadderTarget.angularMomentum : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := ZernikeLadderTarget.q 0 * ZernikeLadderTarget.p 1 - ZernikeLadderTarget.q 1 * ZernikeLadderTarget.p 0

noncomputable def ZernikeLadderTarget.hamiltonian (N : ℕ) (γ : ℕ → ℂ) : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) :=
  ZernikeLadderTarget.p 0 ^ 2 + ZernikeLadderTarget.p 1 ^ 2 + ∑ k ∈ Finset.Icc 1 N, γ k • ZernikeLadderTarget.dot ^ k

noncomputable def ZernikeLadderTarget.monomial (a b c d : ℕ) : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := ZernikeLadderTarget.q 0 ^ a * ZernikeLadderTarget.q 1 ^ b * ZernikeLadderTarget.p 0 ^ c * ZernikeLadderTarget.p 1 ^ d

noncomputable def ZernikeLadderTarget.corrections (N : ℕ) : Submodule ℂ (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) :=
  Submodule.span ℂ {A | ∃ a b c d : ℕ, a + b = c + d ∧ 1 ≤ a + b + c + d ∧ a + b + c + d ≤ 2 * N ∧
    A = ZernikeLadderTarget.monomial a b c d}

def ZernikeLadderTarget.IsSymmetry (N : ℕ) (γ : ℕ → ℂ) (T I : (Module.End ℂ (MvPolynomial (Fin 2) ℂ))) : Prop :=
  I - T ∈ ZernikeLadderTarget.corrections N ∧ I * ZernikeLadderTarget.hamiltonian N γ - ZernikeLadderTarget.hamiltonian N γ * I = 0

noncomputable def ZernikeLadderTarget.k1 : Module.End ℂ (MvPolynomial (Fin 2) ℂ) := ZernikeLadderTarget.angularMomentum

noncomputable def ZernikeLadderTarget.k2 (I I' : (Module.End ℂ (MvPolynomial (Fin 2) ℂ))) : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := (1 / 2 : ℂ) • (I' - I)

noncomputable def ZernikeLadderTarget.k3 (I I' : (Module.End ℂ (MvPolynomial (Fin 2) ℂ))) : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := ZernikeLadderTarget.k1 * ZernikeLadderTarget.k2 I I' - ZernikeLadderTarget.k2 I I' * ZernikeLadderTarget.k1

noncomputable def ZernikeLadderTarget.phi1 (N : ℕ) (γ : ℕ → ℂ) (H K : (Module.End ℂ (MvPolynomial (Fin 2) ℂ))) : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) :=
  (1 / 4 : ℂ) • (H - ∑ k ∈ Finset.Icc 1 N, ((2 * Complex.I) ^ k * γ k) • K ^ k)

noncomputable def ZernikeLadderTarget.phi2 (N : ℕ) (γ : ℕ → ℂ) (H K : (Module.End ℂ (MvPolynomial (Fin 2) ℂ))) : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) :=
  H - ∑ k ∈ Finset.Icc 1 N, ((-2 * Complex.I) ^ k * γ k) • (K - 1) ^ k

noncomputable def ZernikeLadderTarget.phi (N : ℕ) (γ : ℕ → ℂ) (H K : (Module.End ℂ (MvPolynomial (Fin 2) ℂ))) : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)) := ZernikeLadderTarget.phi1 N γ H K * ZernikeLadderTarget.phi2 N γ H K

def wishpool_target_prop : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ γ : ℕ → ℂ, ∃ I I' : (Module.End ℂ (MvPolynomial (Fin 2) ℂ)),
    ZernikeLadderTarget.IsSymmetry N γ (ZernikeLadderTarget.p 1 ^ 2) I ∧ ZernikeLadderTarget.IsSymmetry N γ (ZernikeLadderTarget.p 0 ^ 2) I' ∧
    ∃ K ∈ Algebra.adjoin ℂ {ZernikeLadderTarget.k1, ZernikeLadderTarget.k2 I I', ZernikeLadderTarget.k3 I I'},
    ∃ Kp ∈ Algebra.adjoin ℂ {ZernikeLadderTarget.k1, ZernikeLadderTarget.k2 I I', ZernikeLadderTarget.k3 I I'},
    ∃ Km ∈ Algebra.adjoin ℂ {ZernikeLadderTarget.k1, ZernikeLadderTarget.k2 I I', ZernikeLadderTarget.k3 I I'},
      K * Kp - Kp * K = Kp ∧ K * Km - Km * K = -Km ∧
      Kp * Km = ZernikeLadderTarget.phi N γ (ZernikeLadderTarget.hamiltonian N γ) K ∧
      Km * Kp - Kp * Km = ZernikeLadderTarget.phi N γ (ZernikeLadderTarget.hamiltonian N γ) (K + 1) - ZernikeLadderTarget.phi N γ (ZernikeLadderTarget.hamiltonian N γ) K
