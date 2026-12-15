module
public import P.NumField_Finset_M67439
public import P.DifferentialCoverTransform_M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.NumberFieldResidues
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

theorem basis_coordinates_mul_congr {q q' : ℕ} (s : ℕ) (hq : q' = s * q) {y y' : 𝓞 L}
    (h : basis_coordinates_mod b q y = basis_coordinates_mod b q y') : basis_coordinates_mod b q' ((s : 𝓞 L) * y) = basis_coordinates_mod b q' ((s : 𝓞 L) * y') := by
  subst hq
  funext j
  have hj := congrFun h j
  simp only [basis_coordinates_mod] at hj ⊢
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply,
    nsmul_eq_mul, nsmul_eq_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj ⊢
  push_cast
  rw [← mul_sub]
  exact mul_dvd_mul_left _ hj

theorem lift_basis_coordinates {p q : ℕ} [NeZero p] (h : p = q) (x : mem_of_coordinate_extension D p) :
    exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b q (exists_uniform_adjoint_residual_bound b x)) = exists_uniform_adjoint_residual_bound b x := by
  subst h
  rw [basis_coordinates_mod_lift_1]

theorem recursive_lift_coordinates (ω : characteristic_locus) (m : ℕ) :
    G.recursive_residue_lift_1 m ω = exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M (G.n - m)) (G.recursive_residue_lift_1 m ω)) := by
  cases m with
  | zero => exact (lift_basis_coordinates (by simp [IntegralBasisPrimeParameters.M]) (G.Z ω)).symm
  | succ m =>
    simp only [IntegralBasisPrimeParameters.recursive_residue_lift_1]
    rw [basis_coordinates_mod_lift_1]

theorem recursive_lift_expansion (ω : characteristic_locus) {m : ℕ} (hm : m ≤ G.n) :
    basis_coordinates_mod b (G.M (G.n - m)) (G.recursive_residue_lift_1 m ω) =
      basis_coordinates_mod b (G.M (G.n - m)) (∑ k ∈ Finset.Ico (G.n - m) G.n,
        (G.s : 𝓞 L) ^ (k - (G.n - m)) * exists_uniform_adjoint_residual_bound b (G.X k ω) + (G.s : 𝓞 L) ^ m * exists_uniform_adjoint_residual_bound b (G.Z ω)) := by
  induction m with
  | zero => simp [IntegralBasisPrimeParameters.recursive_residue_lift_1]
  | succ m ih =>
    have ih := ih (by omega)
    have hM : G.M (G.n - (m + 1)) = G.s * G.M (G.n - m) := by
      simp only [IntegralBasisPrimeParameters.M, IntegralBasisPrimeParameters.s]
      rw [show G.n - (G.n - (m + 1)) = G.n - (G.n - m) + 1 by omega, mul_add, mul_one, pow_add]
      ring
    have hlt : G.n - (m + 1) < G.n := by omega
    have hk : G.n - (m + 1) + 1 = G.n - m := by omega
    simp only [IntegralBasisPrimeParameters.recursive_residue_lift_1]
    rw [basis_coordinates_mod_lift_1, basis_coordinates_mod_add, basis_coordinates_mul_congr G.s hM ih, ← basis_coordinates_mod_add,
      Finset.sum_eq_sum_Ico_succ_bot hlt, hk]
    congr 1
    rw [Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum, pow_succ' (G.s : 𝓞 L) m,
      mul_assoc (G.s : 𝓞 L), add_assoc (exists_uniform_adjoint_residual_bound b (G.X (G.n - (m + 1)) ω))]
    congr 2
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [Finset.mem_Ico] at hk'
    rw [← mul_assoc (G.s : 𝓞 L), ← pow_succ' (G.s : 𝓞 L), show k - (G.n - (m + 1)) = k - (G.n - m) + 1 by omega]

theorem lift_sum_identity (ω : characteristic_locus) :
    G.exi_138 0 ω = exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M 0) (lam G ω + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.Z ω))) := by
  have hM : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ t : 𝓞 L,
      exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M k₁) t) = exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.M k₂) t) := by
    rintro k₁ k₂ rfl t
    rfl
  have hS : ((G.S : ℕ) : 𝓞 L) = (G.s : 𝓞 L) ^ G.n := by
    simp only [IntegralBasisPrimeParameters.S, IntegralBasisPrimeParameters.s]
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.Ico (G.n - G.n) G.n, (G.s : 𝓞 L) ^ (k - (G.n - G.n)) * exists_uniform_adjoint_residual_bound b (G.X k ω) +
      (G.s : 𝓞 L) ^ G.n * exists_uniform_adjoint_residual_bound b (G.Z ω) = lam G ω + (G.S : 𝓞 L) * exists_uniform_adjoint_residual_bound b (G.Z ω) := by
    simp only [Nat.sub_self, Nat.sub_zero, lam, ← Finset.range_eq_Ico, hS]
  show G.recursive_residue_lift_1 (G.n - 0) ω = _
  rw [Nat.sub_zero, recursive_lift_coordinates G ω G.n, recursive_lift_expansion G ω le_rfl, hsum]
  exact hM (Nat.sub_self _) _

end com_125.Field.NumberFieldResidues
