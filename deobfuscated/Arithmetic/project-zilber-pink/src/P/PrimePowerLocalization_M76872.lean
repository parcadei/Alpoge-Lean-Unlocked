module
public import P.ImageEqInf_M69161
public import P.BaseChangeMatrixIntertwining_M50123
public import P.IntegralBasisReductionMono_M86804
public import P.KerMaximalAndLiesOver_M07723
public import P.CastIntMatrixFromCols_M85005
public import P.ResidueEmbeddingSum_M44439
public import P.DvdScalarBaseChangeSub_M92940

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace com_125.Field.GaloisDescent_3
open Ari_102 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) (p : PadicComplexValuation L)
  {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (prime_ideal_data : RelativeMeasureTransfer (h.A.pl p.1.P).T h.ω p.1.P p.1.pol_102 u f)

theorem prime_power_localization (ε : ℕ → 𝓞 L) (hε : adic_sequence_condition p.1.P ε) (congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ p.1.pol_102 ^ N)
    (hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ p.1.pol_102 →
      ε N ∈ h_arg_14111 ^ N)
    (hu : subobject_family_compatible (h.A.pl p.1.P).T h.ω ε u) (hu' : subobject_family_compatible (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.pol_102) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    Fin_101.eta_100 (M := (h.A.res p.1.P).M) ((h.integral_basis_reduction p.1.ι S).map (t.map p.1.ι)) =
      prime_ideal_data.T'.exi_111 (prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm (h.transport_subspace p prime_ideal_data S)).map t)) := by
  classical
  have hfin : Finite (𝓞 L →+* prime_field_alg_closure p.1.P) := by
    apply Nat.finite_of_card_ne_zero
    rw [card_residue_maps_eq_finrank (L := L) (p.1.P : ℕ) p.2]
    exact Module.finrank_pos.ne'
  letI : Fintype (𝓞 L →+* prime_field_alg_closure p.1.P) := Fintype.ofFinite _
  have hsum := h.sum_embedding_mass p.2 Finset.univ (fun ι => Finset.mem_univ ι) (ε 1 • t) S
  have hres := com_125.submodule_measure_matrix_bound (A := h.A) p.1.P (derivation_frame_base_change h.ω (ε 1 • t)) (h.e κ S)
  have h_loc_16210 := com_125.Field.DedekindIdeal_2.prime_power_separator_bound h p prime_ideal_data ε hε congruent_one_pow hε0 hu hu' hcard t S
  have h_loc_5629 : ∀ ι : 𝓞 L →+* prime_field_alg_closure p.1.P,
      Fin_101.eta_100 (M := (h.A.res p.1.P).M) ((h.integral_basis_reduction ι S).map ((ε 1 • t).map ι)) =
        if RingHom.ker ι = RingHom.ker p.1.ι then
          Fin_101.eta_100 (M := (h.A.res p.1.P).M) ((h.integral_basis_reduction ι S).map (t.map ι)) else 0 := by
    intro ι
    split_ifs with hk
    · have bounded_field_representation_one : ι (ε 1) = 1 := by
        have h1 : ε 1 - 1 ∈ RingHom.ker ι := by
          rw [hk]
          have h2 := congruent_one_pow 1
          rw [pow_one] at h2
          exact h2
        rwa [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h1
      have hm : (ε 1 • t).map ι = t.map ι := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, bounded_field_representation_one]
      rw [hm]
    · have house_zero_2 : ι (ε 1) = 0 := by
        have h0 := hε0 1 (RingHom.ker ι) (RingHom.ker_isPrime ι) (prime_mem_ker ι) hk
        rwa [pow_one, RingHom.mem_ker] at h0
      have hm : (ε 1 • t).map ι = 0 := by
        ext i j
        simp [Matrix.map_apply, Matrix.smul_apply, house_zero_2]
      rw [hm, int_102.Sub.map_zero_matrix]
      exact Fin_101.bottom_weight_eq_zero
  have h_mem_439 := com_125.Field.ResidueFieldDegree.residue_embedding_sum Finset.univ (fun ι => Finset.mem_univ ι) p.1.ι hcard
    (fun ι => Fin_101.eta_100 (M := (h.A.res p.1.P).M) ((h.integral_basis_reduction ι S).map (t.map ι)))
    (fun ι₁ ι₂ h12 => h.frobenius_mass_comparison ι₁ ι₂ h12 t S)
  rw [Finset.sum_filter] at h_mem_439
  simp_rw [← h_loc_5629] at h_mem_439
  have hlo_102 : (f : ℝ) * Fin_101.eta_100 (M := (h.A.res p.1.P).M) ((h.integral_basis_reduction p.1.ι S).map (t.map p.1.ι)) =
      (f : ℝ) * prime_ideal_data.T'.exi_111 (prime_ideal_data.iso κ' (((prime_ideal_data.iso κ).symm (h.transport_subspace p prime_ideal_data S)).map t)) := by
    rw [← h_mem_439, hsum, ← h_loc_16210]
    exact hres
  have hf : (f : ℝ) ≠ 0 := by
    intro eq_zero_of_rat_mul_integral
    have h_loc_6604 : f = 0 := by exact_mod_cast eq_zero_of_rat_mul_integral
    rw [h_loc_6604, pow_zero] at hcard
    have hsub := (Nat.card_eq_one_iff_unique.mp hcard).1
    rw [Ideal.Quotient.subsingleton_iff] at hsub
    have h1 : (1 : 𝓞 L) ∈ p.1.pol_102 := hsub ▸ Submodule.mem_top
    simp [Pair.pol_102, RingHom.mem_ker] at h1
  exact mul_left_cancel₀ hf hlo_102

end com_125.Field.GaloisDescent_3
