import P.GramFormEqDivergencePow_M59200
import P.AnalyticOnNhdValue_M80041
import P.ExistsAuxiliaryOfOrbitApproximation_M89013
import P.ValuationReductionInTower_M89735

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

def residue_function_set (g M : ℕ) : Set (Der_100 g M → ℂ) :=
  {p | ∃ τ, Siegel_1 τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • theta_value_at_level M τ}

noncomputable def theta_power_series {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K)
    (b : Der_100 g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def polynomial_reduction_condition_4 : Prop :=
  ∀ g M : ℕ, matrix_dimension_bound_1 g ≤ M → 4 ∣ M → ∀ p : Der_100 g M → ℂ, p ∈ residue_function_set g M ↔
  (∃ χ, relation_map_condition χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ,
    G.IsHomogeneous (polynomial_size_majorant (matrix_size_bound_7 g M)) →
    (∀ q ∈ residue_function_set g M, eval q G = 0) → eval p G = 0

def polynomial_lifting_condition_6 : Prop :=
  ∀ g M : ℕ, matrix_dimension_bound_1 g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (Der_100 g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ residue_function_set g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ,
    d.degree ≤ matrix_size_bound_7 g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (theta_power_series M (complex_phase (2 / M ^ 2))) G) = 0)

def _root_.ArithmeticAnalysis.System.system_label_condition {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) →
    ξ ∈ K

end NumberFieldEmbeddings_1

end

section

namespace ArithmeticAnalysis

open MvPolynomial Filter Topology

namespace System

variable {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} {X : System σ ι S B} {χ : γ →
    ι}

private def germ_dvd_of_principal_ideal (X : System σ ι S B) (s : S) (x : ℂ × (σ → ℂ)) : ι → ℂ := x.1 • X.value s x.2

private theorem exists_reduced_germ_representative {p : ι → ℂ} (hp : p ∈ X.con_100) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ germ_dvd_of_principal_ideal X s x = p := by
  obtain ⟨s, ξ, hξ, c, hc, rfl⟩ := hp
  obtain ⟨s', coordinate_values, h_loc_11991, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', coordinate_values), mul_ne_zero hc hc', h_loc_11991, by rw [germ_dvd_of_principal_ideal, h, smul_smul]⟩

private theorem analytic_at_principal_germ (s : S) {x : ℂ × (σ → ℂ)} (hx : x.2 ∈ X.domain) :
    AnalyticAt ℂ (germ_dvd_of_principal_ideal X s) x :=
  analyticAt_fst.smul ((X.analytic_on_nhd_value s _ hx).comp analyticAt_snd)

private theorem eventually_germ_mem_cone {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, germ_dvd_of_principal_ideal X s z ∈ X.con_100 := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using ⟨s, z.2, h2,
      z.1, h1, rfl⟩

private theorem period_function_invariance (hX : X.admissible_index_map id) (hχ : X.system_label_condition χ) :
    ∀ p ∈ X.con_100, ∃ (φ : ℂ × (σ → ℂ) → ι → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧ φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.con_100) ∧ ∀ v, fderiv ℂ φ e v = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := exists_reduced_germ_representative hp
  have hd := X.differential_identity hξ
  refine ⟨germ_dvd_of_principal_ideal X s, (c, ξ), analytic_at_principal_germ s hd, rfl, eventually_germ_mem_cone hc hd, ?_⟩
  rintro ⟨a, w⟩ wed_100
  have hg := (X.analytic_on_nhd_value s _ hd).differentiableAt.hasFDerivAt
  have hφ := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).smul (hg.comp (c, ξ) hasFDerivAt_snd)
  have hrel : c • fderiv ℂ (X.value s) ξ w + a • X.value s ξ = 0 := by
    rw [show fderiv ℂ (germ_dvd_of_principal_ideal X s) (c, ξ) = _ from hφ.fderiv] at wed_100
    simpa using wed_100
  have hw : w = 0 := hX s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    refine (hasDerivAt_pi.1 (hg.comp_hasDerivAt_of_eq 0 hl (by simp)) l).congr_deriv ?_
    have hc' : c ≠ 0 := hc
    have e : c * fderiv ℂ (X.value s) ξ w l + a * X.value s ξ l = 0 := congrFun hrel l
    rw [id]
    field_simp
    linear_combination e
  obtain ⟨K, -, -, h1, h2⟩ := hχ s 1 one_pos
  have h0 : X.value s ξ ≠ 0 := fun h => h1 ξ (h2 ξ hξ fun _ => by simp [h]) h
  have ha : a = 0 := by simpa [hw, h0] using hrel
  rw [ha, hw, Prod.mk_zero_zero]

private theorem mem_cone_of_closure_nonvanishing [Finite γ] [Nonempty γ] (hχ : X.system_label_condition χ) :
    ∀ p ∈ closure X.con_100, (∀ c, p (χ c) ≠ 0) → p ∈ X.con_100 := by
  intro p hp h0
  obtain ⟨δ, hδ, h_mem_1783⟩ : ∃ δ > (0 : ℝ), ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := by
    have h : ∀ᶠ δ : ℝ in 𝓝 0, ∀ c, δ * ‖p‖ < ‖p (χ c)‖ := eventually_all.2 fun c =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h0 c)
    exact ((h.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin (f := 𝓝[>] 0)).exists.imp
      fun _ k => ⟨k.2, k.1⟩
  choose K hK hd h1 h2 using fun s => hχ s δ hδ
  choose m hm h_loc_22619 using fun s =>
    (hK s).exists_forall_le' ((X.analytic_on_nhd_value s).continuousOn.mono (hd s)).norm
    fun ξ hξ => norm_pos_iff.2 (h1 s ξ hξ)
  have hU : IsOpen ((⋂ c, {q : ι → ℂ | δ * ‖q‖ < ‖q (χ c)‖}) ∩ {q | ‖q‖ < ‖p‖ + 1}) :=
    (isOpen_iInter_of_finite fun c => isOpen_lt (by fun_prop) (by fun_prop)).inter
      (isOpen_lt continuous_norm continuous_const)
  have hT : IsCompact (⋃ s, germ_dvd_of_principal_ideal X s '' (Metric.closedBall 0 ((‖p‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (analytic_at_principal_germ s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨Set.mem_iInter.2 h_mem_1783,
    lt_add_one ‖p‖⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact ⟨s, x.2, hd s hx.2, x.1, left_ne_zero_of_mul (h0 (Classical.arbitrary γ)), rfl⟩
  · rintro q ⟨⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced_germ_representative hq
    have hxK := h2 s _ hx fun c => by
      have k : δ * ‖x.1 • X.value s x.2‖ < ‖x.1 * X.value s x.2 (χ c)‖ := Set.mem_iInter.1 tangent_size_one_of_height_axioms c
      rw [norm_smul, norm_mul, mul_left_comm] at k
      exact le_of_mul_le_mul_left k.le (norm_pos_iff.2 hc)
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (h_loc_22619 s _ hxK) (norm_nonneg _)).trans
      ((norm_smul x.1 (X.value s x.2)).ge.trans (le_of_lt rat_norm_inv_two_le_one))

private theorem cone_eval_eq_zero_of_eventually (G : MvPolynomial ι ℂ) :
    ∀ p ∈ X.con_100, (∀ᶠ q in 𝓝[X.con_100] p, eval q G = 0) → ∀ q ∈ X.con_100, eval q G = 0 := by
  rintro p hp hG _ ⟨s', ζ, hζ, d, -, rfl⟩
  obtain ⟨s, x, hc, hx, rfl⟩ := exists_reduced_germ_representative hp
  obtain ⟨ξ, hξ, c, -, h⟩ := X.conjugate s' s ζ hζ
  have hd := X.differential_identity hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (germ_dvd_of_principal_ideal X s x) G) (Set.univ ×ˢ X.domain) := fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (analytic_at_principal_germ s hx.2)
  rw [h, smul_smul]
  change eval (germ_dvd_of_principal_ideal X s (d * c, ξ)) G = 0
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(analytic_at_principal_germ s hd).continuousAt, eventually_germ_mem_cone hc hd⟩).eventually hG)
    (Set.mk_mem_prod (Set.mem_univ (d * c)) hξ)

end System

theorem System.polynomial_relations_of_system_labels {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B)
    (hX : X.admissible_index_map id) {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → ι} (hχ : X.system_label_condition χ) {p : ι →
      ℂ}
    (h₀ : ∀ c, p (χ c) ≠ 0) (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous (polynomial_size_majorant B) →
      (∀ q ∈ X.con_100, eval q G = 0) → eval p G = 0) : p ∈ X.con_100 := by
  have ne (c : γ) : ∃ q ∈ X.con_100, q (χ c) ≠ 0 := by
    by_contra h
    push Not at h
    have r : polynomial_size_majorant B ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    have k := hp (MvPolynomial.X (χ c) ^ polynomial_size_majorant B) (isHomogeneous_X_pow _ _) fun q hq => by
      simp [h q hq, r]
    simp [h₀ c] at k
  obtain ⟨w, hw⟩ := complex_cone_projection (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := polynomial_size_majorant B) (T := X.con_100) (by
      rintro _ ⟨s, ξ, hξ, c, hc, rfl⟩ d hd
      exact ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, smul_smul _ _ _⟩)
    (period_function_invariance hX hχ) ne (mem_cone_of_closure_nonvanishing hχ) cone_eval_eq_zero_of_eventually
      (coordinate_power_condition_holds σ ι S B X)
  exact mem_cone_of_closure_nonvanishing hχ p
    (homogeneous_projection_relation hw (fun e => h₀ (Classical.arbitrary γ) (congrFun e _)) hp) h₀

end ArithmeticAnalysis

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

variable {g M : ℕ}

private theorem has_sum_group_by_degree {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D →
    Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) :
      HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v wed_100 => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v wed_100) f]
  refine hasSum_sum_of_ne_finset_zero fun v wed_100 => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem complex_phase_pow_mod (hM : M ≠ 0) (N : ℤ) :
    complex_phase (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = complex_phase (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [complex_phase, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _),
    ← complex_phase_even (N / (M : ℤ) ^ 2), complex_phase, complex_phase,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem abs_coordinate_le_degree (v : Fin g → ℤ) (i : Fin g) :
    |v i| ≤ (place_degree_bound v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (place_degree_bound v).degree := Finsupp.le_degree s(i, i) (place_degree_bound v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem theta_series_periodic_transform (hM : M ≠ 0) (b : Der_100 g M) :
    has_fourier_expansion_2 {ξ | is_period_matrix (exists_pos_period_on M ξ)}
    (theta_power_series M (complex_phase (2 / M ^ 2)) b) fun ξ => theta_value_at_level M (exists_pos_period_on M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ :=
    fun x => complex_phase (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * prod_units_zpow (place_degree_bound x) ξ else 0
  have wed_100 : ∀ l i, (M : ℂ) * exists_uniform_model_threshold (residue_period_coordinates b) l i = v l i := fun l i => by
    simp only [exists_uniform_model_threshold, residue_period_coordinates, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have h_loc_5629 : ∀ l, complex_relation_coefficient b * term (exists_pos_period_on M ξ) (residue_period_coordinates b) l = F (v l) :=
    fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [complex_phase_pow_mod hM, term, quadratic_form_eq_weighted_sum (wed_100 l), complex_phase_add, mul_left_comm, mul_comm,
      complex_relation_coefficient,
      ← complex_phase_add]
    congr 2
    simp only [dotProduct, complexify_vector_1, residue_period_coordinates, v, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (theta_value_at_level M (exists_pos_period_on M ξ) b) := by
    have h := (summable_norm_weighted_theta_term hξ.2 (residue_period_coordinates b) none).of_norm.hasSum.mul_left
      (complex_relation_coefficient b)
    rw [theta_value_factorization hξ.1, ← period_coordinate_none_1 hξ.1]
    simpa only [Option.elim_none, one_mul, period_coordinate_eq_tsum, Function.comp_def, ← h_loc_5629] using h
  have h2 : HasSum F (theta_value_at_level M (exists_pos_period_on M ξ) b) :=
    (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ},
    (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      place_degree_bound x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := has_sum_group_by_degree h2 place_degree_bound (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => parabolic_lie_automorphism_exp_of_nilpotent_ad (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
        Finset.mem_Icc.2 (abs_le.1 (abs_coordinate_le_degree x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, theta_power_series, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, parabolic_lie_automorphism_exp_of_nilpotent_ad he]

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

variable {g M : ℕ}

private theorem finite_and_card_le (hM : M ≠ 0) (p : CharacteristicPhaseAction g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → paired_residue_indices (Fin g) M → paired_residue_indices (Fin g) M × Polynomial.nthRootsFinset
    (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.phase_pow_eq_one b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| CharacteristicPhaseAction.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b =>
      congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (paired_residue_indices (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_phase_mul_coeff (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) (b : paired_residue_indices (Fin g) M) :
    ‖s.phase b * complex_relation_coefficient (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.phase_pow_eq_one b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (relation_factor_pow_eq_one _) (by positivity), one_mul]

private theorem automorphic_norm_eq (hM : M ≠ 0) (s : CharacteristicPhaseAction g M) {Ω : Matrix (Fin g) (Fin g) ℂ}
    (h : is_period_matrix Ω)
    (b : paired_residue_indices (Fin g) M) : ‖s.null Ω b‖ = ‖theta_value_1 Ω (residue_period_coordinates (s.map b))‖ := by
  rw [CharacteristicPhaseAction.null, theta_value_factorization h.1, ← mul_assoc, norm_mul, norm_phase_mul_coeff hM,
    one_mul]

private theorem theta_null_norm_lower_bound (hM : M ≠ 0) (hL : matrix_dimension_bound_1 g ≤ M) (s : CharacteristicPhaseAction g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Med_100 Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.exists_theta_norm_ge_half_1 hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (automorphic_norm_eq hM _ h.exi_130 a).symm).trans (norm_le_pi_norm _ a)

private theorem torsion_phase_scale_comparison {s t : CharacteristicPhaseAction g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ}
    (hs : s.PrescribedLocalFactors Ω W)
    (ht : t.PrescribedLocalFactors Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem exists_periodic_cone_chart (hL : matrix_dimension_bound_1 g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (Der_100 g M) S (matrix_size_bound_7 g M)) (o : S),
      X.domain = {ξ | is_period_matrix (exists_pos_period_on M ξ)} ∧
      X.domain.Nonempty ∧ X.con_100 = residue_function_set g M ∧ X.admissible_index_map id ∧ (∀ χ, relation_map_condition χ →
        X.system_label_condition χ) ∧
      (∀ ξ, X.value o ξ = theta_value_at_level M (exists_pos_period_on M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : Der_100 g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := finite_and_card_le (g := g) hM CharacteristicPhaseAction.torsion_phase_transformation
  let := Fintype.ofFinite {s : CharacteristicPhaseAction g M // s.torsion_phase_transformation}
  have local_pair_relation : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (Der_100 g M) {s : CharacteristicPhaseAction g M // s.torsion_phase_transformation}
    (matrix_size_bound_7 g M) :=
    { domain := {ξ | is_period_matrix (exists_pos_period_on M ξ)}
      reduced := {ξ | Med_100 (exists_pos_period_on M ξ)}
      value := fun s ξ => s.1.null (exists_pos_period_on M ξ)
      pos := by unfold matrix_size_bound_7; positivity
      card_sym_square_le := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      finite_and_card_torsion_phase_le := by
        rw [← Nat.card_eq_fintype_card, matrix_size_bound_7]
        omega
      isOpen := is_open_period_locus
      isPreconnected := preconnected_period_domain
      differential_identity := fun ξ hξ => Med_100.exi_130 hξ
      sub_add_mem_lattice_of_weierstrass_eq := fun ξ hξ t ht => orbit_approximation_add hξ ht
      exists_bound_on_forms := fun s b => by
        refine ((((finite_matrix_estimate_holds g M (s.1.map b) none).mul_mem_add_filtration (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, relation_factor_pow_eq_one (s.1.map b)⟩)).mul_mem_add_filtration (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.phase_pow_eq_one b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by
              nlinarith))
        rw [CharacteristicPhaseAction.null, theta_value_factorization hξ.1, period_coordinate_none_1 hξ.1,
          Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.1
        exact ⟨coordinate_values, k₁, torsion_phase_scale_comparison h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := integral_scaling_avoid_primes h₁
        obtain ⟨t, k₃, k₄⟩ := exists_characteristic_phase_action hM h₂ h₁ k₂
        obtain ⟨coordinate_values, rfl⟩ := exists_period_of_symmetric hM k₁.symm
        exact ⟨⟨t, k₃⟩, coordinate_values, k₁, torsion_phase_scale_comparison h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((reduced_period_matrix_domain g).reciprocal_radius_condition _ hξ).shift (by
          simpa using local_pair_relation) (B := matrix_size_bound_7 g M)
          (by rw [matrix_size_bound_7]; omega) ht
        have k := matrix_tolerance_condition.exists_combined_theta_data (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [automorphic_norm_eq hM _ k, ← period_entry_none k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ matrix_size_bound_7 g M :=
          Nat.cast_le.2 (by rw [matrix_size_bound_7]; omega)
        push_cast at e
        refine (norm_period_matrix_entry_le local_pair_relation im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (theta_null_norm_lower_bound hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := CharacteristicPhaseAction.gram_form_eq_divergence_pow (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : is_period_matrix (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) :=
      ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := exists_period_of_symmetric hM h.1
    exact ⟨ξ, show is_period_matrix (exists_pos_period_on M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := exists_period_of_symmetric hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine eq_zero_of_period_zero hM (Med_100.period_variation_of_differentiability hξ hL (period_matrix_is_symm v)
      (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * complex_relation_coefficient (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_phase_mul_coeff hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * complex_relation_coefficient (s.1.map a))⁻¹
    simp only [X, id, CharacteristicPhaseAction.null, theta_value_factorization (period_matrix_is_symm _),
      ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [period_map_affine] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, compact_preimage_period_matrix hM (is_compact_bounded_period_matrices g (C / (δ * (1 / 2)) / ρ)),
      fun ξ hξ => hξ.1.exi_130,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (theta_null_norm_lower_bound hM hL s.1 hξ.1)),
        fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.perturbed_intersection_bound χ hχ (torsion_card_le_degree_pow 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (theta_null_norm_lower_bound hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((automorphic_norm_eq hM _ (Med_100.exi_130 hξ) _).trans_le (Med_100.theta_norm_exponential_decay hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by
      positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * period_matrix_bound (exists_pos_period_on M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e =>
      ?_) _).symm⟩
    simpa [e] using norm_phase_mul_coeff hM s.1 j

end NumberFieldEmbeddings_1

end

section

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis

private theorem ne_zero_of_dimension_bound {g M : ℕ} (h : matrix_dimension_bound_1 g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold matrix_dimension_bound_1; positivity) h).ne'

theorem polynomial_reduction_property_3 : polynomial_reduction_condition_4 := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ :=
      holomorphic_norm_ne_zero finite_matrix_principle_2 exists_congruent_automorphic_nonzero (ne_zero_of_dimension_bound hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [theta_value_factorization hτ.1]
    exact mul_ne_zero (complex_phase_ne_zero _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, scalar_eq_zero_of_tangent_relation, proper, -⟩ := exists_periodic_cone_chart hL h₄
    rw [← cone] at h ⊢
    exact X.polynomial_relations_of_system_labels scalar_eq_zero_of_tangent_relation (proper χ hχ) h₀ h

theorem polynomial_lifting_condition_holds_1 : polynomial_lifting_condition_6 := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := exists_periodic_cone_chart hL h₄
  rw [← cone]
  refine X.fourier_expansion_linear_relation ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact theta_series_periodic_transform (ne_zero_of_dimension_bound hL) b

end NumberFieldEmbeddings_1

end
