import P.LocalComponentLifting_M78262
import P.Tower_M62188
import P.EventuallyResidueMeasureEstimate_M69312
import P.LogarithmicScale_M58217

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite eventually_iff_affine_relations lift_mono_bounds le_threshold_of_le_million)

variable (num : residue_configuration_condition_1) (zero : residue_count_condition) (succ : degree_height_successor_step) (small : exists_rational_compatible_reduction_lift)
include num zero succ small

section FiltrationBreakpoints
variable [K : Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n : ℕ} [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]
theorem rational_estimate_of_parameter_bounds (hA : d.UniformBoxBounds C) (hn : 1 ≤ n) (dependent_of_height_axioms : (108 * n + 72) * (n + 1) + 9 ≤ K.al) {j a c : ℕ} (hj : j ≤ n)
    (ha : a ≤ 9 * n + 5) (hc : 256 ≤ c) : measure_scale_condition_1 d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, residue_model_condition_1 (𝒮 p)) j a c := by
  have h_le_2985 : (12 * (9 * n + 5) + 12) * (n + 1) + 9 ≤ K.al := by rwa [show 12 * (9 * n + 5) + 12 = 108 * n + 72 by ring]
  filter_upwards [eventually_iff_affine_relations.2 fun _ h => h, lift_mono_bounds ha hc, w_arith.Pri_100.eventually_scale_bounds] with s hs m pos 𝒮 h_arg_627 V hV sz
  have e : ((s.height_one_prime_weight : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have adm : BoundedAdjointLattice n (9 * n + 5) s := ⟨hn, by omega, h_le_2985, hs⟩
  have low : ∀ p, ∃ (D : CommonMeasureFamily (𝒮 p).W) (L : FiltrationBreakpoints D (weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by
    rw [e]; exact h_arg_627 p
  choose D L link using low
  let T : PairedFiltrationBreakpoints (9 * n + 5) 𝒮 := ⟨D, L, fun p => (exists_additive_lp_isometry (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → degree_height_condition d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  obtain ⟨y, hy, hl⟩ := small T hA adm j hj (all j j le_rfl hj) V hV sz
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem uniform_box_valuation_estimate (hA : d.UniformBoxBounds C) (hn : 1 ≤ n) (C₁ : ℝ) [Pri_100.has_normalized_inverse_data C₁] (dependent_of_height_axioms : (108 * n + 72) * (n + 1) + 9 ≤ K.al)
    {c : ℕ} (hc : 530 + 224 * n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ j : Fin n,
    ∀ 𝒮 : w_arith.Pri_100.Inv_100 A n 10 s, (∀ p, residue_model_condition_1 (𝒮 p)) → ∀ z : ℝ, 10 * s.FinitePlacePairing n 10 ≤ z → z ≤ C₁ * s.J →
      w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (eval_append_rename_right s 5) (finsum_over_fiber_eq_base_add_ite s * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  have exi_138 : 108 * n + 72 ≤ K.al := by nlinarith
  have all : ∀ j ≤ n, ∀ a, a + 9 * j ≤ 9 * n + 5 →
      measure_scale_bound d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, residue_model_condition_1 (𝒮 p)) C₁ j a (256 + 224 * j) := fun j => by
    induction j with
    | zero =>
      exact fun _ a _ => Filter.Eventually.mono
        ((w_arith.Pri_100.modular_measure_estimate_zero hA le_rfl C₁ a).mono (Nat.zero_le _)) fun s h 𝒮 _ => h 𝒮
    | succ j ih =>
      intro hj a' ha
      obtain ⟨a, complex_linear_part_basis, h⟩ := normalized_inverse_measure_bound (𝒢 := fun _ 𝒮 => ∀ p, residue_model_condition_1 (𝒮 p)) hA le_rfl C₁ hj a' (by omega)
      obtain ⟨c, aeval_tower_eq_eval_map, hc⟩ := h (256 + 224 * j) (by omega)
      rw [show 256 + 224 * (j + 1) = c by omega]
      exact hc (rational_estimate_of_parameter_bounds num zero succ small hA hn dependent_of_height_axioms hj (by omega) (by omega)) (ih (by omega) a (by omega))
  refine eventually_all.2 fun j => ?_
  filter_upwards [all (j + 1) j.2 5 (by omega), lift_mono_bounds (le_refl 5) (show 256 + 224 * ((j : ℕ) + 1) ≤ c by omega)]
    with s H m 𝒮 h_arg_627 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 h_arg_627 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
end FiltrationBreakpoints

theorem uniform_box_degree_estimate {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {C : ℝ} (h : d.UniformBoxBounds C) {n m b c : ℕ} {C₁ J t : ℝ} (hn : 1 ≤ n)
    (exi_136 : n ≤ m) (exponent_condition : 10 ≤ m) (h_arg_6738 : C₁ ≤ m) (polynomial_scale_index : C ≤ m) (hb : (108 * n + 72) * (n + 1) + m + 10 ≤ b) (hc : 530 + 224 * n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (h_loc_18716 : t ^ (b * c) ≤ J) (exh_100 : Real.log J ≤ t) :
    w_arith.Pri_100.moment_bound_condition d (fun p _ _ _ 𝒥 => Pri_101.moment_admissibility (p := p) 𝒥) n 10 C₁ b
      (max (b * c) (10 * ((n + 4) * 10 + 21))) J t := by
  let K : Ari_100 := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : Pri_100.has_normalized_inverse_data (n : ℝ) := ⟨Nat.cast_le.2 exi_136⟩
  have : Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 exponent_condition⟩
  have : Pri_100.has_normalized_inverse_data C₁ := ⟨h_arg_6738⟩
  have : Pri_100.has_normalized_inverse_data C := ⟨polynomial_scale_index⟩
  have all := eventually_iff_affine_relations.1 ((uniform_box_valuation_estimate num zero succ small h hn C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((w_arith.Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by omega)).and (w_arith.Pri_100.eventually_scale_bounds.and (w_arith.Pri_100.eventually_mul_pow_le_scale 2 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))))))
  have place_mul_norm_pow_le_one : (7 : ℝ) ≤ t := (le_threshold_of_le_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have blo_104 : (7 : ℝ) ≤ J :=
    place_mul_norm_pow_le_one.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans h_loc_18716)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → Ari_100.AffineRelationSystem ⟨J, l⟩ := fun l hl hl' => by
    have ten_101 : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, ten_101, ?_, exh_100⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) ten_101) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT h_loc_18716 place_mul_norm_pow_le_one
  have e_t : ∀ s : Sc, hom_200 s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have complex_coordinates : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    exists_normalized_moment_bounds (p := p) (A.res p) n _ Λ hη complex_coordinates (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (blo_104.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' log_height_le_of_size_bound => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.FinitePlacePairing ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * 10 + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  obtain ⟨y, hy, reduction_of_canonical_height_hypotheses, h_loc_9509, hlo_168⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) (fun p => hL p.1 p.2.1 p.2.2 l) z hz₀ hz' L log_height_le_of_size_bound
  refine ⟨y, reduction_of_canonical_height_hypotheses, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, h_loc_9509, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * 10 + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite, w_arith.Pri_100.weight_pairing_of_twisted_conjugacy, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have h_linIndep_45 : DependsOn (fun ω => E ω ≠ derivation_residue_set _ L ω) (I : Set prime_measure_index) := fun ω ω' hω => by
      simp only [derivation_residue_set, depends_on_iff_kernel_condition.2 hI hω, depends_on_iff_kernel_condition.2 hI' hω]
    have := hlo_168 ⟨p, h₁, h₂⟩ hp E ⟨hE, (event_weight_eq_finite_weight h_linIndep_45).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [w_arith.Pri_100.eval_append_rename_right, e_t]; linarith)

theorem prime_log_estimate_5 : logarithmic_bound_condition_2 := by
  intro A d h n J t hn hT blo_104 exh_100
  have m₁ : n ≤ mem_sup_multiples_iff 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ mem_sup_multiples_iff 2000 n := le_max_right _ _
  have H := uniform_box_degree_estimate num zero succ small d h (C₁ := 2) (b := logarithmic_scale n) (c := log_growth_index n) hn m₁ (by omega)
    (by exact_mod_cast (show 2 ≤ mem_sup_multiples_iff 2000 n by omega)) (by exact_mod_cast m₂) le_rfl le_rfl hT blo_104 exh_100
  have e : 10 * ((n + 4) * 10 + 21) ≤ logarithmic_scale n * log_growth_index n :=
    le_trans (by unfold log_growth_index; omega) (Nat.mul_le_mul_right _ (show 2 ≤ logarithmic_scale n by unfold logarithmic_scale; omega))
  rwa [max_eq_left e] at H

end w_arith.E.PrimePowerResidues
