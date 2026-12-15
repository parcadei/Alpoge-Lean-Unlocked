import P.LocalComponentLifting_M78262
import P.SiegelUniformizationCompEquiv_M37323

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Finset

namespace residue_set_bound

variable {K : Type} [Field K] {M : Fin_101.{0} K} {k : ℕ}

theorem transform_norm_triangle_bound [Infinite K] (D D' : weighted_atlas_transform.Data_1 M k) (b : Fin k)
    (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) ≤ isi_100 (D.z b) + isi_100 (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : weighted_atlas_transform.Data_1 M (j + 1) → weighted_atlas_transform.Data_1 M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using AverageEstimates.bounded_integral_filtration_zero
               · simpa [Function.update_of_ne h] using E.int a }
  let com_108 : weighted_atlas_transform.Data_1 M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      exists_uniform_weight_relation := fun v w h => D.exists_uniform_weight_relation (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have mab_100 : ∀ E : weighted_atlas_transform.Data_1 M (j + 1), dist (E.exi_107.exi_113 p) ((drop E).exi_107.exi_113 p) ≤ isi_100 (E.z b) :=
      fun E => by
    refine (weighted_atlas_transform.dist_eval_le_sum_dist E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, isi_100]
  have left : ∀ E : weighted_atlas_transform.Data_1 M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).exi_107.exi_113 p = com_108.exi_107.exi_113 p := fun E hE hle_121 => by
    have := weighted_atlas_transform.data_reindex_shift com_108 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, com_108, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, com_108, hle_121 _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := mab_100 D
  have n₂ := mab_100 D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.exi_107.exi_113 p) (D'.exi_107.exi_113 p) (com_108.exi_107.exi_113 p)]

def prime_ideal_extension_step {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem fin_three_cast_injective_1 {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (prime_ideal_extension_step σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem derivation_mem_of_generators {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ prime_ideal_extension_step σ a ∧ prime_ideal_extension_step σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem extension_index_update_self {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    prime_ideal_extension_step (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [prime_ideal_extension_step]

theorem extension_step_update_ne {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    prime_ideal_extension_step (Function.update σ b i) a = prime_ideal_extension_step σ a := by
  simp [prime_ideal_extension_step, Function.update_of_ne h]

variable [CharZero K]

def tra_117 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, weighted_atlas_transform.is_bounded_integral_filtration (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    weighted_atlas_transform.Data_1 M k where
  g a := cast_int_matrix K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  exists_uniform_weight_relation a b h := by simpa [cast_int_matrix] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem transform_bilinear_bound (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, weighted_atlas_transform.is_bounded_integral_filtration (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (tra_117 z hz x hx).exi_107.polynomial_measure_constant (tra_117 z hz x hx).exi_107 ≤
      ∑ a, matrix_family_bilinear_form (z (x a)) ((tra_117 z hz x hx).exi_107.exi_113 ((x a : K), 1)) := by
  rw [← weighted_atlas_transform.Data_1.measure_constant_eq, weighted_atlas_transform.Data_1.PolynomialGrowthFiltration]
  have dg := AverageEstimates.fixed_pair_coefficient_bound_nonneg (tra_117 z hz x hx).exi_107
  have theta_addition_condition_of_plane_curve : ∀ a, (tra_117 z hz x hx).exi_107.matrix_action_weight ((tra_117 z hz x hx).g a)
      ((tra_117 z hz x hx).z a)
      ((tra_117 z hz x hx).R a) ≤ matrix_family_bilinear_form (z (x a)) ((tra_117 z hz x hx).exi_107.exi_113 ((x a : K), 1)) :=
          fun a => by
    have := (weighted_atlas_transform.matrix_action_weight_le ((tra_117 z hz x hx).det a) (tra_117 z hz x hx).exi_107 _ _
      ((tra_117 z hz x hx).int a)).2
    have e : (-(tra_117 z hz x hx).g a 0 1, (tra_117 z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [tra_117, cast_int_matrix]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => theta_addition_condition_of_plane_curve a]

theorem inverse_square_error_bound {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have ideal_height_bound_of_extension := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end residue_set_bound

open residue_set_bound in
theorem residue_set_estimate : residue_set_bound := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → weighted_atlas_transform.Data_1 M k := fun σ => tra_117 z hz (prime_ideal_extension_step σ) (fin_three_cast_injective_1 σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).exi_107.exi_113 ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).exi_107.polynomial_measure_constant (D σ).exi_107
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => matrix_family_bilinear_form (z (prime_ideal_extension_step σ b)) (h σ (prime_ideal_extension_step σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    matrix_family_bilinear_form (z (prime_ideal_extension_step (Function.update σ b i) b)) (h σ (prime_ideal_extension_step (Function.update σ b i) b))
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => transform_bilinear_bound z hz (prime_ideal_extension_step σ) (fin_three_cast_injective_1 σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (pairing_sub_le_dist_mul_norm _ _ _).trans ?_
    have mab_100 : dist (h (Function.update σ b i) (prime_ideal_extension_step (Function.update σ b i) b))
        (h σ (prime_ideal_extension_step (Function.update σ b i) b)) ≤ r + r :=
      (transform_norm_triangle_bound (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, tra_117, extension_step_update_ne σ ha])
        (fun a ha => by simp [D, tra_117, extension_step_update_ne σ ha])
            (AverageEstimates.one_point_factor_ne_zero (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), matrix_family_bilinear_form (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i,
      q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv
        (fun p => matrix_family_bilinear_form (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, extension_index_update_self]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => AverageEstimates.expect_update_eq_expect_1 (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) :=
      fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), matrix_family_bilinear_form (z (s + 1)) (h σ (s + 1))) ≤
      k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), matrix_family_bilinear_form (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨prime_ideal_extension_step σ, D σ, derivation_mem_of_generators σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, isi_100 (h σ x) ^ 2 = G σ :=
      fun x => ((D σ).exi_107.invariant_eq_square (AverageEstimates.one_point_factor_ne_zero _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * matrix_family_bilinear_form (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [dist_sq_eq_symm_integral, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, hr, mul_pow, norm]
    push_cast
    ring
  have zero : isi_100 ((k : ℝ≥0)⁻¹ • (D σ).exi_107.exi_113 (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [gauss_valuation_smul, mul_pow, ← (D σ).exi_107.invariant_eq_square (AverageEstimates.one_point_factor_ne_zero _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib,
      ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact inverse_square_error_bound (by exact_mod_cast hk) hσ

end w_arith.E.PrimePowerResidues

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right)

section InterpolationHypotheses
variable {n : ℕ} {q : ℕ → ℕ}

private theorem factorial_exp_bound_ne {q q' l l' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') (eva_108 : q ≠ q') :
    sum_sq_norm_inner_matrix_mul_vec_eq q l ≠ sum_sq_norm_inner_matrix_mul_vec_eq q' l' := fun e => by
  have := congrArg Prod.fst e
  simp only [sum_sq_norm_inner_matrix_mul_vec_eq] at this
  omega

private def galois_tower_of_constant_period (hq : ∀ i, 2 ≤ q i) (eva_108 : ∀ i < n, q i ≠ q (i + 1)) (idx : ℕ → ℕ) :
    ProjectiveKobayashiChain n q where
  idx := idx
  box i := Classical.choose (exists_box_of_factorial_bound_ne (hq i) (hq (i + 1))
      (factorial_exp_bound_ne (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (eva_108 i i.2)))
  level_seven_fiber_relations i := Classical.choose_spec (exists_box_of_factorial_bound_ne (hq i) (hq (i + 1))
      (factorial_exp_bound_ne (l := idx i) (l' := idx (i + 1)) (hq i) (hq (i + 1)) (eva_108 i i.2)))

private theorem exists_chain_avoiding (hq : ∀ i, 2 ≤ q i) (eva_108 : ∀ i < n, q i ≠ q (i + 1)) (c : ProjectiveKobayashiChain n q)
    (I : Finset prime_measure_index) :
    ∃ c' : ProjectiveKobayashiChain n q, (∀ i < n, c'.idx i = c.idx i) ∧ c'.name n ∉ I := by
  obtain ⟨l, hl⟩ := exists_factorial_index_outside (q n) I
  refine ⟨galois_tower_of_constant_period hq eva_108 fun i => if i < n then c.idx i else l,
      fun i hi => by simp [galois_tower_of_constant_period, hi], ?_⟩
  simpa [ProjectiveKobayashiChain.name, galois_tower_of_constant_period] using hl

private theorem observable_of_names_mem {c : ProjectiveKobayashiChain n q} {I : Finset prime_measure_index} (h : ∀ i < n, c.name i ∈ I) :
    observable_relation (fun ω (i : Fin n) => c.X i ω) (fin_110 I) := fun ω ω' e => funext fun i => by
  have : ω (c.name i) = ω' (c.name i) := congrFun e ⟨c.name i, h i i.2⟩
  simp only [ProjectiveKobayashiChain.X, exists_geometric_bound_of_generators, ProjectiveKobayashiChain.name] at this ⊢
  rw [this]
end InterpolationHypotheses

section h_arg_1114
variable [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n a : ℕ} {s : Sc} {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s}
  {T : PairedFiltrationBreakpoints a 𝒮}
  {c c' : ProjectiveKobayashiChain n (size n s)} {I : Finset prime_measure_index} {u : A.M.F} {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}

private theorem shadow_approximation_mono_1 (h : RationalShadowApproximation d T c I u uo R B ς e δ) {R' B' h_arg_6303 e' δ' : ℝ} (hR : R ≤ R')
    (hB : B ≤ B')
    (h_arg_11528 : ς ≤ h_arg_6303) (he : e ≤ e') (hδ : δ ≤ δ') : RationalShadowApproximation d T c I u uo R' B' h_arg_6303 e' δ' :=
  ⟨h.rat.mono hR hB, h.mem, h.fix, h.good.mono h_arg_11528 fun _ hp =>
      ⟨hp.1.trans he, fun E hE hI => (hp.2 E hE hI).trans hδ⟩⟩

private theorem shadow_approximation_congr (h : RationalShadowApproximation d T c I u uo R B ς e δ)
    (hc : ∀ i < n, c'.idx i = c.idx i) :
    RationalShadowApproximation d T c' I u uo R B ς e δ := by
  obtain ⟨rat, mem, fix, good⟩ := h
  refine ⟨rat, fun i hi => ?_, fix, good.mono le_rfl fun p hp => ⟨hp.1, fun E hE hI => ?_⟩⟩
  · simpa only [ProjectiveKobayashiChain.name, hc i hi] using mem i hi
  · have key : (fun ω (i : Fin n) => E ω i + derivation_residue_set _ (exists_uniform_adjoint_residual_bound (c'.X i)) ω) = fun ω i =>
        E ω i + derivation_residue_set _ (exists_uniform_adjoint_residual_bound (c.X i)) ω := by
      funext ω i
      simp only [ProjectiveKobayashiChain.X, hc i i.2]
    have := hp.2 E hE hI
    rw [← key] at this
    exact this

private def filtration_breakpoint_condition (d : SubspaceDegree A) (T : PairedFiltrationBreakpoints a 𝒮) (k : ℕ) : Prop :=
  ∃ (c : ProjectiveKobayashiChain n (size n s)) (I : Finset prime_measure_index) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    RationalShadowApproximation d T c I u uo (s.lam * hom_200 s ^ 2 + 4 * k) (s.lam ^ 2 + k * s.lam ^ 4) (2 * k * s.inu_100 3)
        (1 + 5 * k) (2 * k) ∧
    c.name n ∉ I ∧ isi_100 u ^ 2 + k * (local_component_lifting n a s ^ 2 / 2) ≤ (s.lam * hom_200 s / 10) ^ 2
end h_arg_1114

private theorem parameter_power_bounds {t l ε n k : ℝ} (ht : 100 ≤ t) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1)
    (abv_100 : t ^ 6 ≤ ε ^ 3 * l)
    (hn1 : 1 ≤ n) (hn : n ≤ t) (matrix_comparison_of_local_data : 0 ≤ k) (hk : 50 * ε ^ 2 * k ≤ t ^ 4) :
    4 * k ≤ l * t ^ 2 ∧ l ^ 2 + k * l ^ 4 ≤ l ^ 5 ∧ 46 * l * t ^ 2 ≤ (ε * l / t) ^ 2 ∧ 10 * k + 7 ≤
        ε * l / t ∧
      n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) ≤ ε ∧ 2 * k * l⁻¹ ^ 3 ≤ ε ∧ l⁻¹ ≤ t / 20 := by
  have exc_101 : 0 < t := by linarith
  have h_le_409 : 100 ^ 6 ≤ t ^ 6 := by gcongr
  have hl : 0 < l := by
    by_contra h
    nlinarith [pow_pos hε 3, pow_pos exc_101 6, not_lt.1 h]
  have hε2 : ε ^ 3 * l ≤ ε ^ 2 * l := by nlinarith [pow_pos hε 2]
  have h_le_70 : ε ^ 2 * l ≤ ε * l := by nlinarith [pow_pos hε 1]
  have level_ne_one : ε * l ≤ l := by nlinarith
  have hP : t ^ 6 ≤ ε ^ 2 * l := abv_100.trans hε2
  have analytic_estimate_of_local_bounds : t ^ 4 * t ^ 2 = t ^ 6 := by ring
  have h_le_6542 : 100 ^ 2 ≤ t ^ 2 := by gcongr
  have exists_compatible_local_transform : 50 * t ^ 2 * k ≤ l := by
    have : ε ^ 2 * (50 * t ^ 2 * k) ≤ ε ^ 2 * l := by nlinarith [pow_pos exc_101 2]
    exact le_of_mul_le_mul_left this (by positivity)
  have h_le_1483 : 2 * k + 2 ≤ l := by nlinarith
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_lt_43 : 0 < l ^ 4 := by positivity
    have : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  · rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hP hl.le, pow_pos exc_101 4]
  · rw [le_div_iff₀ exc_101]
    have h1 : ε ^ 2 * (10 * k * t) ≤ ε ^ 2 * (ε * l / 5) := by nlinarith [pow_pos exc_101 5]
    have h2 := le_of_mul_le_mul_left h1 (by positivity)
    nlinarith [pow_pos exc_101 5]
  · have e : n * (2 * k * l⁻¹ ^ 3 + 2 * l⁻¹ ^ 3) = n * (2 * k + 2) / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : n * (2 * k + 2) ≤ t * l := mul_le_mul hn h_le_1483 (by linarith) exc_101.le
    have mem_base_of_mem_dvr_localizations : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    have h_le_5284 : 1 ≤ l := by nlinarith
    have core_of_structural_hypotheses : t ≤ ε * l := by linarith
    have hll : l ≤ l ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hll (by positivity : (0 : ℝ) ≤ ε * l)]
  · have e : 2 * k * l⁻¹ ^ 3 = 2 * k / l ^ 3 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hl 2]
  · rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith

private theorem ten_variable_degree_induction {P : ℕ → Prop} {G : Prop} (M : ℕ) (h0 : P 0) (hb : ∀ k, P k → k ≤ M)
    (hs : ∀ k, P k → G ∨ P (k + 1)) : G := by
  have key : ∀ m k, P k → M < k + m → G := by
    intro m
    induction m with
    | zero => intro k hk hlt; exact absurd (hb k hk) (by omega)
    | succ m ih => intro k hk hlt; exact (hs k hk).elim id fun h => ih (k + 1) h (by omega)
  exact key (M + 1) 0 h0 (by omega)

theorem finite_set_of_modular_lifting (h_arg_5223 : residue_configuration_condition_1) (h_arg_8180 : finite_residue_condition)
    (h_arg_10351 : modular_lifting_condition)
    (h_arg_6976 : shadow_approximation_displacement_bound) : residue_finset_condition_1 := by
  intro K A d C n a s _ _ _ 𝒮 T hd hadm
  obtain ⟨-, -, abv_100, -, -, -, log_height_le_of_size_bound, exh_100⟩ := h_arg_8180 hadm
  have hT : (10 : ℝ) ^ 6 ≤ hom_200 s := (w_arith.Pri_100.le_threshold_of_le_million le_rfl).trans hadm.ok.1
  have exc_101 : 0 < hom_200 s := by linarith
  have hl : hom_200 s ≤ s.lam := by simpa using hadm.ok.pow_le_lambda (a := 1) (by have := K.add_four_le; omega)
  have blo_104 : s.lam ^ 5 ≤ s.J := hadm.ok.lambda_pow_le_scale (by have := K.exponent_lower_bound; omega)
  have hJ1 : 1 ≤ s.J := (one_le_pow₀ (by linarith)).trans blo_104
  have h_le_3015 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ1
  have hε0 : 0 < exi_112 n a s := pow_pos (inv_pos.2 exc_101) _
  have congruent_one_pow : exi_112 n a s ≤ 1 := pow_le_one₀ (inv_nonneg.2 exc_101.le)
      (inv_le_one_of_one_le₀ (by linarith))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
  have hnt : (n : ℝ) ≤ hom_200 s := (w_arith.Pri_100.le_family_threshold (n : ℝ)).trans hadm.ok.1
  have hti : s.inu_100 3 = s.lam⁻¹ ^ 3 := rfl
  have h_loc_6126 : local_component_lifting n a s = exi_112 n a s * s.lam / hom_200 s := rfl
  have hnum := fun k hk => parameter_power_bounds (by linarith) hε0 congruent_one_pow abv_100 hn1 hnt (Nat.cast_nonneg k) hk
  have rat_norm_inv_two_le_one : ∀ i, 2 ≤ size n s i := fun i => by show 2 ≤ s.exists_valuation_adapted_coordinates n 10 ^ _ + 2; omega
  have : ∀ i, NeZero (size n s i) := fun i => ⟨by have := rat_norm_inv_two_le_one i; omega⟩
  have h_lt_1185 : ∀ i < n, 2 * ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have e : 3 * n + 51 - i = 3 * n + 51 - (i + 1) + 1 := by omega
    show 2 * (s.hom_100 n 10 (3 * n + 51 - (i + 1)) : ℝ) * s.J ^ 45 ≤ s.hom_100 n 10 (3 * n + 51 - i)
    rw [e]
    exact log_height_le_of_size_bound _
  have exists_square_parameter_configuration : ∀ i < n, ((size n s (i + 1) : ℕ) : ℝ) * s.J ^ 45 ≤ size n s i := fun i hi => by
    have := h_lt_1185 i hi
    have : (0 : ℝ) ≤ (size n s (i + 1) : ℕ) * s.J ^ 45 := by positivity
    linarith
  have eva_108 : ∀ i < n, size n s i ≠ size n s (i + 1) := fun i hi h => by
    have h1 := h_lt_1185 i hi
    rw [h] at h1
    have h2 : (2 : ℝ) ≤ size n s (i + 1) := by exact_mod_cast rat_norm_inv_two_le_one (i + 1)
    nlinarith
  have hmono : ∀ i, size n s i ≤ size n s 0 := by
    have hm : Monotone (s.hom_100 n 10) := monotone_nat_of_le_succ fun k => by
      have := log_height_le_of_size_bound k
      have : (s.hom_100 n 10 k : ℝ) ≤ s.hom_100 n 10 (k + 1) := by
        nlinarith [(Nat.cast_nonneg (s.hom_100 n 10 k) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    exact fun i => hm (by omega)
  obtain ⟨c₀, -, -⟩ := exists_chain_avoiding rat_norm_inv_two_le_one eva_108 (galois_tower_of_constant_period rat_norm_inv_two_le_one eva_108 fun _ => 0) ∅
  obtain ⟨c₁, hc₁, h_arg_5044⟩ := exists_chain_avoiding rat_norm_inv_two_le_one eva_108 c₀
      (Finset.univ.image fun i : Fin n => c₀.name i)
  set I₁ := Finset.univ.image fun i : Fin n => c₀.name i
  have mem₁ : ∀ i < n, c₁.name i ∈ I₁ := fun i hi => by
    simp only [ProjectiveKobayashiChain.name, hc₁ i hi]
    exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  set Z := fun ω (i : Fin n) => c₁.X i ω
  have int_109 : Loc Z := (FiniteMeasureModels.loc_finite_coordinate_projection I₁).smooth_curve_pair_function (observable_of_names_mem mem₁)
  have hH : H Z ≤ hom_200 s ^ 2 / 400 := by
    refine (number_field_zeta_condition.ResidueDistributions.entropy_le_log_card int_109).trans ?_
    have hQ : (Fintype.card (∀ i : Fin n, ZMod (size n s i)) : ℝ) ≤ (size n s 0 : ℝ) ^ n := by
      rw [Fintype.card_pi]
      simp only [ZMod.card]
      have : ∏ i : Fin n, size n s i ≤ size n s 0 ^ n := by
        simpa using Finset.prod_le_pow_card Finset.univ (fun i : Fin n => size n s i)
            (size n s 0) fun i _ => hmono i
      exact_mod_cast this
    calc Real.log (Fintype.card (∀ i : Fin n, ZMod (size n s i))) ≤
          Real.log ((size n s 0 : ℝ) ^ n) :=
          Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) hQ
      _ = n * Real.log (size n s 0) := Real.log_pow _ _
      _ ≤ hom_200 s ^ 2 / 400 := by linarith
  obtain ⟨C', rfl, exi_115⟩ := w_arith.Pri_100.eventually_entropy_le_of_local hd 1 (by have := K.exponent_lower_bound; omega)
  obtain ⟨w, hw, h_loc_15996⟩ := w_arith.Pri_100.eventually_iff_affine_relations.1 exi_115 s hadm.ok Z int_109 (by nlinarith)
  set ℓ := scale_tolerance (weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight
  have hlo : (ℓ : ℝ) ≤ s.lam := by
    have : (0 : ℝ) ≤ weight_pairing_of_twisted_conjugacy s := by unfold weight_pairing_of_twisted_conjugacy; positivity
    have h_ne_zero_180 : ((s.height_one_prime_weight : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
    show ((lo (weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight).toNNReal : ℝ) ≤ s.lam
    rw [Real.coe_toNNReal', lo, h_ne_zero_180]
    exact max_le (by nlinarith) (by linarith)
  have hF : isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) ≤ hom_200 s / 20 :=
    (abs_le_of_sq_le_sq' (by rw [local_value_sq_eq int_109]; nlinarith) (by positivity)).2
  have start : filtration_breakpoint_condition d T 0 := by
    obtain ⟨-, -, -, -, -, -, hinv⟩ := hnum 0 (by simp; positivity)
    refine ⟨c₁, I₁, ℓ • w, fun p => ℓ • witt_lift_matrix_condition (𝒮 p).W Z, ⟨?_, mem₁, fun p g hg => ?_, ?_⟩, ?_, ?_⟩
    · refine (hw.smul hd ℓ).mono ?_ ?_ <;> push_cast <;> nlinarith [ℓ.2]
    · rw [smul_comm, (bounded_parameter_set_of_loc int_109).mono (observable_of_names_mem mem₁) g hg]
    · refine hol_101.pri_100 (by simp) fun p => ⟨?_, ?_⟩
      · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, EquivariantResidueModel.map_nnreal_smul, EquivariantResidueModel.map_valuation_matrix_of_loc _ int_109, ← residue_map_valuation_matrix p.1 int_109, MetricCone.dist_smul_smul]
        have h1 := (dist_map_to_residue_field_le p.1 w _).trans h_loc_15996
        have h2 : s.lam * s.inu_100 1 = 1 := by
          rw [Sc.inu_100, pow_one, mul_inv_cancel₀ (by linarith)]
        push_cast
        nlinarith [ℓ.2, dist_nonneg (x := A.map_105 p.1 w) (y := A.map_105 p.1 (witt_lift_matrix_condition A.toNormalizedMeasureAction Z))]
      · have := h_arg_10351 (T.low p) c₁ (h_arg_5223 hadm p).1
            (h_arg_5223 hadm p).2.1 exists_square_parameter_configuration rat_norm_inv_two_le_one mem₁
        convert this using 2
        simp
    · exact h_arg_5044
    · have hw' : isi_100 w ≤ hom_200 s / 20 + s.inu_100 1 := by
        have : isi_100 w ≤ isi_100 (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) + dist w (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) :=
          (dist_triangle w (witt_lift_matrix_condition A.toNormalizedMeasureAction Z) 0).trans_eq (add_comm _ _)
        linarith
      have h1 : s.inu_100 1 ≤ hom_200 s / 20 := by simpa [Sc.inu_100] using hinv
      have h3 : isi_100 (ℓ • w) ≤ s.lam * hom_200 s / 10 := by
        rw [gauss_valuation_smul]
        nlinarith [ℓ.2, matrix_norm_nonneg w]
      have h4 := pow_le_pow_left₀ (matrix_norm_nonneg _) h3 2
      push_cast
      linarith
  have bound : ∀ k, filtration_breakpoint_condition d T k → 50 * exi_112 n a s ^ 2 * k ≤ hom_200 s ^ 4 := by
    rintro k ⟨c, I, u, uo, -, -, hN⟩
    have h1 : (k : ℝ) * (local_component_lifting n a s ^ 2 / 2) * (100 * hom_200 s ^ 2) ≤
        (s.lam * hom_200 s / 10) ^ 2 * (100 * hom_200 s ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (isi_100 u)]) (by positivity)
    have h2 : (k : ℝ) * (local_component_lifting n a s ^ 2 / 2) * (100 * hom_200 s ^ 2) =
        50 * exi_112 n a s ^ 2 * k * s.lam ^ 2 := by
      rw [h_loc_6126]; field_simp; ring
    have h3 : (s.lam * hom_200 s / 10) ^ 2 * (100 * hom_200 s ^ 2) = hom_200 s ^ 4 * s.lam ^ 2 := by ring
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_right h1 (pow_pos (by linarith) 2)
  refine ten_variable_degree_induction ⌊hom_200 s ^ 4 / (50 * exi_112 n a s ^ 2)⌋₊ start
      (fun k hk => Nat.le_floor ?_) fun k hk => ?_
  · rw [le_div_iff₀ (by positivity)]
    linarith [bound k hk]
  obtain ⟨c, I, u, uo, hS, h_arg_3587, hN⟩ := hk
  obtain ⟨hR, hB, hΨ, hτ, h_arg_11528, h_arg_6283, -⟩ := hnum k (bound k ⟨c, I, u, uo, hS, h_arg_3587, hN⟩)
  rw [← h_loc_6126] at hΨ hτ
  rw [← hti] at h_arg_11528 h_arg_6283
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_loc_6445 : isi_100 u ≤ 3 / 2 * s.lam * hom_200 s := by
    have h2 : isi_100 u ^ 2 ≤ (s.lam * hom_200 s / 10) ^ 2 := by
      nlinarith [mul_nonneg matrix_comparison_of_local_data (sq_nonneg (local_component_lifting n a s))]
    have h3 := mul_pos (by linarith : 0 < s.lam) exc_101
    have := (abs_le_of_sq_le_sq' h2 (by linarith)).2
    linarith
  choose Ψ u' h_loc_2887 hst h_mem_1416 hper using h_arg_6976 T hd hadm hS (by linarith)
      (by linarith) h_loc_6445 h_arg_3587
  by_cases h_loc_15676 : ∃ i, local_component_lifting n a s ^ 2 < Ψ i
  · right
    obtain ⟨i, hi⟩ := h_loc_15676
    obtain ⟨c', hc', h_arg_1484⟩ := exists_chain_avoiding rat_norm_inv_two_le_one eva_108 c (insert (c.name n) I)
    refine ⟨c', insert (c.name n) I, u' i, h_loc_2887 i,
      shadow_approximation_congr (shadow_approximation_mono_1 (hst i) ?_ ?_ ?_ ?_ ?_) hc', h_arg_1484, ?_⟩ <;> push_cast
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith [h_mem_1416 i]
  · left
    have h_loc_18716 : ∀ i, Ψ i ≤ local_component_lifting n a s ^ 2 := fun i => not_lt.1 fun h => h_loc_15676 ⟨i, h⟩
    have h_le_4907 : 0 ≤ local_component_lifting n a s := by linarith
    refine ⟨c, I, u, uo, shadow_approximation_mono_1 hS (by linarith) (by linarith) h_arg_6283 (by linarith)
        (by linarith), h_arg_3587,
      (hol_101.outside_exception_forall hper).mono h_arg_11528 fun p hp i => (hp i).trans ?_⟩
    have := (Real.sqrt_le_sqrt (h_loc_18716 i)).trans_eq (Real.sqrt_sq h_le_4907)
    linarith

end w_arith.E.PrimePowerResidues

end

end
