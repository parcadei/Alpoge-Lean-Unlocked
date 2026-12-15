import P.ModelLiftingPrinciples_M45104
import P.SeriesEquivMapSmul_M86866
import P.PlaneCoordinateInterpolation_M61981

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
open Genus_1 (FixedPairDecomposition laurent_series_condition)
open ArithmeticProducts (shift QuadraticAlgebraPresentation)

variable {g n k d : ℕ}

private theorem meromorphic_pullback_relation (transfer_definable_iff_from_distinguished_model : meromorphic_growth_condition) {M : CyclicInvariantDivisor ℂ g n} (hM : M.theta_value_entry_nonvanishing) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : analytic_family_type k d n}
    (hu : analytic_family_extension_condition M a a' u) (wed_100 : analytic_family_extension_condition M a a' v) : u = v := by
  obtain ⟨w, θ, τ, -, -, -, h⟩ := transfer_definable_iff_from_distinguished_model g n k d Unit ⊤ M.card_mul_error_le (fun _ => M) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hM, rfl⟩) (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [((h ()).1 u).1 hu, ((h ()).1 v).1 wed_100]

private theorem analytic_variation_of_normalized_gap_basis (transfer_definable_iff_from_distinguished_model : meromorphic_growth_condition) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {O : Set ℂ} (hO : IsOpen O) (eva_108 : O.Nonempty) {G : Finset ℕ} {M : ℂ → CyclicInvariantDivisor ℂ g n}
    (hM : ∀ s ∈ O, (M s).theta_value_entry_nonvanishing ∧ (M s).card_mul_error_le = G) (hc : ∀ q, ContinuousOn (fun s => (M s).eval2_pderiv_sum_smul_map q) O)
    {α : ℂ → Fin k → ℂ} {α' : ℂ → Fin (k + 1) → ℂ} (hα : ∀ j, ContinuousOn (fun s => α s j) O)
    (hα' : ∀ j, ContinuousOn (fun s => α' s j) O) (a : Fin k → ℂ) :
    ∃ v : ℂ × ℂ → analytic_family_type k d n, ∀ s ∈ O, ∀ l, ContinuousAt v (s, l) ∧
      analytic_family_extension_condition (M s) ((1 - l) • α s + l • a) ((1 - l) • α' s) (v (s, l)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := eva_108
  let S : Subalgebra ℂ (ℂ × ℂ → ℂ) :=
    { carrier := {F | ContinuousOn F (O ×ˢ univ)}
      mul_mem' := fun h₁ h₂ => ContinuousOn.mul h₁ h₂
      add_mem' := fun h₁ h₂ => ContinuousOn.add h₁ h₂
      algebraMap_mem' := fun _ => continuousOn_const }
  have hfst : ∀ {F : ℂ → ℂ}, ContinuousOn F O → ContinuousOn (fun p : ℂ × ℂ => F p.1) (O ×ˢ univ) := fun h =>
    h.comp continuousOn_fst fun _ hp => hp.1
  have hsnd : ContinuousOn (fun p : ℂ × ℂ => 1 - p.2) (O ×ˢ univ) := continuousOn_const.sub continuousOn_snd
  let M₁ : ℂ × ℂ → CyclicInvariantDivisor ℂ g n := fun p => if p.1 ∈ O then M p.1 else M s₀
  obtain ⟨v, θ, τ, h₁, h₂, h₃, h₄⟩ := transfer_definable_iff_from_distinguished_model g n k d (ℂ × ℂ) S G M₁ (fun p => (1 - p.2) • α p.1 + p.2 • a)
    (fun p => (1 - p.2) • α' p.1) hk hg hd
    (fun p => by
      by_cases hp : p.1 ∈ O
      · simpa [M₁, hp] using hM p.1 hp
      · simpa [M₁, hp] using hM s₀ hs₀)
    (fun q => ContinuousOn.congr (hfst (hc q)) fun p hp => by simp [M₁, hp.1])
    (fun j => (hsnd.mul (hfst (hα j))).add (continuousOn_snd.mul continuousOn_const))
    fun j => hsnd.mul (hfst (hα' j))
  refine ⟨v, fun s hs l => ⟨?_, ?_⟩⟩
  · have hn : O ×ˢ (univ : Set ℂ) ∈ 𝓝 (s, l) := (hO.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩
    have hC : ∀ {F : ℂ × ℂ → ℂ}, F ∈ S → ContinuousAt F (s, l) := fun hF => ContinuousOn.continuousAt hF hn
    exact ((continuousAt_pi.2 fun i => hC (h₁ i)).prodMk (continuousAt_pi.2 fun i => hC (h₂ i))).prodMk
      (continuousAt_pi.2 fun i => (hC (h₃ i).1).prodMk (hC (h₃ i).2))
  · have h := ((h₄ (s, l)).1 (v (s, l))).2 rfl
    simpa [M₁, hs] using h

private theorem analytic_family_along_affine_line (transfer_definable_iff_from_distinguished_model : meromorphic_growth_condition) {M : CyclicInvariantDivisor ℂ g n} (hM : M.theta_value_entry_nonvanishing) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {α a : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : ℂ → analytic_family_type k d n}
    (wed_100 : ∀ l, analytic_family_extension_condition M ((1 - l) • α + l • a) ((1 - l) • α') (v l)) (h0 : (v 0).Num_100) :
    {l | ¬(v l).Num_100}.Finite := by
  let P : ℂ[X] →ₐ[ℂ] ℂ → ℂ := AlgHom.pi fun l => Polynomial.aeval l
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ P.range := fun c => P.range.algebraMap_mem c
  have hX : (fun l : ℂ => l) ∈ P.range := (AlgHom.mem_range _).2 ⟨X, funext fun l => by simp [P]⟩
  obtain ⟨w, θ, τ, -, -, -, h⟩ := transfer_definable_iff_from_distinguished_model g n k d ℂ P.range M.card_mul_error_le (fun _ => M) (fun l => (1 - l) • α + l • a)
    (fun l => (1 - l) • α') hk hg hd (fun _ => ⟨hM, rfl⟩) (fun q => hconst _)
    (fun j => add_mem (mul_mem (sub_mem (hconst 1) hX) (hconst (α j))) (mul_mem hX (hconst (a j))))
    fun j => mul_mem (sub_mem (hconst 1) hX) (hconst (α' j))
  have hw : ∀ l, v l = w l := fun l => ((h l).1 (v l)).1 (wed_100 l)
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 θ.2
  have hθ : ∀ l, θ.1 l = q.eval l := fun l => by rw [← hq]; simp [P]
  have tan_101 : q ≠ 0 := fun h₀ => (h 0).2.1.2 (hw 0 ▸ h0) (by rw [hθ, h₀, eval_zero])
  refine (finite_setOfPred_isRoot tan_101).subset fun l hl => ?_
  by_contra hr
  exact hl (hw l ▸ (h l).2.1.1 (by rwa [hθ]))

private theorem value_affine_combination (p : ℕ → ℂ) (l : ℂ) (y y' : ℂ⸨X⸩) :
    value_1 p ((1 - l) • y + l • y') = (1 - l) * value_1 p y + l * value_1 p y' := by
  have hfin : ∀ z : ℂ⸨X⸩, (Function.support fun j : ℕ => z.coeff (-(j : ℤ)) * p j).Finite := fun z => by
    refine (Set.finite_Iic (-z.order).toNat).subset fun j hj => ?_
    by_contra h
    apply hj
    simp only [Set.mem_Iic, not_le] at h
    show z.coeff (-(j : ℤ)) * p j = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_mul]
  simp only [value_1, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, add_mul, mul_assoc]
  rw [finsum_add_distrib ((hfin y).subset (Function.support_mul_subset_right _ _))
    ((hfin y').subset (Function.support_mul_subset_right _ _)), mul_finsum, mul_finsum]

private theorem shift_affine_combination (C : FixedPairDecomposition ℂ g) (k : ℕ) (l : ℂ) (b b₁ : Fin k → ℂ) :
    shift C k ((1 - l) • b + l • b₁) = (1 - l) • shift C k b + l • shift C k b₁ := by
  simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  module

private theorem affine_family_coordinate_interpolation {M : CyclicInvariantDivisor ℂ g n} (l : ℂ) {b b₁ : Fin k → ℂ} {b' : Fin (k + 1) → ℂ}
    {v v₀ v₁ : analytic_family_type k d n} (wed_100 : analytic_family_extension_condition M ((1 - l) • b + l • b₁) ((1 - l) • b') v) (h₀ : analytic_family_extension_condition M b b' v₀)
    (h₁ : analytic_family_extension_condition M b₁ 0 v₁) (i : Fin n) : v.2 i = (1 - l) • v₀.2 i + l • v₁.2 i := by
  have h' : (1 - l) • b' = (1 - l) • b' + l • (0 : Fin (k + 1) → ℂ) := by simp
  rw [wed_100.2 i, h₀.2 i, h₁.2 i, h', shift_affine_combination, shift_affine_combination, value_affine_combination, value_affine_combination]
  simp

private theorem continuous_at_weighted_scale {κ : ℂ × ℂ → ℂ} {v : ℂ × ℂ → analytic_family_type k d n} {x : ℂ × ℂ}
    (hκ : ContinuousAt κ x) (wed_100 : ContinuousAt v x) : ContinuousAt (fun x => analytic_family_type.eval_weighted_homogeneous_scale (κ x) (v x)) x :=
  (ArithmeticProducts.continuous_weighted_evaluation hκ wed_100.fst).prodMk (continuousAt_pi.2 fun i =>
    ((hκ.pow k).mul (continuousAt_pi.1 wed_100.snd i).fst).prodMk ((hκ.pow (k + 1)).mul (continuousAt_pi.1 wed_100.snd i).snd))

private theorem ordered_family_iso_transports_parameters (cl : ArithmeticProducts.Bou_101) (tr : matrix_family_continuity_condition) (hk : 0 < k) (hg : 2 * g ≤ k)
    {M M' : CyclicInvariantDivisor ℂ g n} (hM : M.theta_value_entry_nonvanishing) (hM' : M'.theta_value_entry_nonvanishing) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : M.OrderedFamilyIso M' μ Φ)
    {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : analytic_family_type k d n}
    (hu : analytic_family_extension_condition M' (ArithmeticProducts.tower_transform Φ μ k (shift M.toFixedPairDecomposition k a))
      (ArithmeticProducts.tower_transform Φ μ (k + 1) (shift M.toFixedPairDecomposition (k + 1) a')) u) :
    analytic_family_extension_condition M a a' (u.eval_weighted_homogeneous_scale ((μ : ℂ)⁻¹)) := by
  obtain ⟨φ, hφ, h_measurable_34⟩ := cl.exists_subset_shift_of_norm_le hM.1 hg a
  obtain ⟨f, hf, hfm⟩ := cl.exists_subset_shift_of_norm_le hM.1 (hg.trans k.le_succ) a'
  obtain ⟨φ', hφ', h_loc_15386⟩ := ArithmeticProducts.exists_shifted_tower_transform cl hM'.1 h.1 h_measurable_34
  obtain ⟨f', hf', lie_generators_eq_smul⟩ := ArithmeticProducts.exists_shifted_tower_transform cl hM'.1 h.1 hfm
  have key := ((tr k d n μ⁻¹ u hk).2.2 g M M' Φ a a' (ArithmeticProducts.tower_transform Φ μ k (shift M.toFixedPairDecomposition k a))
    (ArithmeticProducts.tower_transform Φ μ (k + 1) (shift M.toFixedPairDecomposition (k + 1) a')) hg hM hM' (by rwa [inv_inv])).2
  rw [Units.val_inv_eq_inv_val] at key
  refine key ?_ ?_ hu
  · rw [← hφ, ← hφ']
    have e := congrArg Subtype.val h_loc_15386
    simp only [ArithmeticProducts.ordered_family_ring_equiv, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  · rw [← hf, ← hf']
    have e := congrArg Subtype.val lie_generators_eq_smul
    simp only [ArithmeticProducts.ordered_family_ring_equiv, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem differential_extension_bound : differential_span_condition := by
  intro E transfer_definable_iff_from_distinguished_model tr ce g n k d N e M M' a a' y hg h_loc_13566 hd hM hb h_loc_23375 hy
  obtain ⟨hN, r, hr, hdiff, hC', Φ, hΦ, hiso⟩ := hM
  have cl := E.bounded_height_interpolation
  have admissible_polynomial_family_estimate := E.field_differential_condition
  have nm := E.intermediate_field_differential_condition_2
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have exi_115 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  have h_loc_2581 : ∀ m : ℤ, ContinuousOn (fun s : ℂ => s ^ m) (ball 0 r \ {0}) := fun m =>
    continuousOn_id.zpow₀ m fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, (μ : ℂ) = s ^ e ∧ (M (s ^ N)).OrderedFamilyIso (M' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have h_mem_1899 : ∀ s ∈ ball (0 : ℂ) r \ {0}, (M' s).quadruple_pair_condition := fun s hs => by
    obtain ⟨μ, -, h⟩ := hI s hs
    have h_le_2894 := hy (s ^ N)
    refine ((tr k d n μ⁻¹ (y (s ^ N)) hk).2.2 g _ _ (Φ s) a a' a a' hg' h_le_2894.1 (hC' s hs.1).2
      (by rwa [inv_inv])).1.1 ⟨(ArithmeticProducts.plane_coordinate_condition.related_images_iff_integral cl admissible_polynomial_family_estimate nm h_le_2894.1.1 hk hg' h_le_2894.2.1.1).1 h_le_2894.2.2.1.1.1,
        fun i j hij => h_le_2894.2.2.2 ?_⟩
    show ((y (s ^ N)).2 i).2 = ((y (s ^ N)).2 j).2
    rw [h_le_2894.2.1.2 i, h_le_2894.2.1.2 j, hij]
  let z : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ k * ((y (s ^ N)).2 i).1
  let w : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ (k + 1) * ((y (s ^ N)).2 i).2
  have h_le_8158 : ∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0 := fun i => by
    have hp : AnalyticAt ℂ (fun s : ℂ => s ^ N) 0 := analyticAt_id.pow N
    have h0 : (fun s : ℂ => s ^ N) 0 = 0 := zero_pow hN.ne'
    have hs : MeromorphicAt (fun s : ℂ => s ^ e) 0 := analyticAt_id.meromorphicAt.zpow e
    have h₁ : MeromorphicAt (fun s => ((y s).2 i).1) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (h_loc_23375 i).1
    have h₂ : MeromorphicAt (fun s => ((y s).2 i).2) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (h_loc_23375 i).2
    exact ⟨(hs.pow k).mul (h₁.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp),
      (hs.pow (k + 1)).mul (h₂.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp)⟩
  have h_exists_120 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (M' s).quadruple_pair_condition ∧ Function.Injective fun i => w i s := by
    filter_upwards [exi_115] with s hs
    exact ⟨h_mem_1899 s hs, fun i j hij => (hy (s ^ N)).2.2.2
      (mul_left_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ hs.2)) hij)⟩
  obtain ⟨a₁, u, hu, hgen, hcusp, hnorm, center_eq_comap_1⟩ := ce g n k d M' r z w hg hr h_loc_13566 hd hdiff hC' hb h_le_8158 h_exists_120
  obtain ⟨v, wed_100⟩ := analytic_variation_of_normalized_gap_basis transfer_definable_iff_from_distinguished_model hk hg' hd hO exi_115.exists (M := M') (G := (M' 0).card_mul_error_le)
    (fun s hs => ⟨(hC' s hs.1).2, (hC' s hs.1).1⟩) (fun q => (hdiff q).continuousOn.mono sdiff_subset)
    (ArithmeticProducts.continuous_on_rescaled_coeff (C := fun s => (M (s ^ N)).toFixedPairDecomposition) hΦ (h_loc_2581 e) a)
    (ArithmeticProducts.continuous_on_rescaled_coeff (C := fun s => (M (s ^ N)).toFixedPairDecomposition) hΦ (h_loc_2581 e) a') a₁
  refine ⟨u, ⟨hN, hu, hgen, hcusp, fun p => (v p).eval_weighted_homogeneous_scale (p.1 ^ (-e)), ?_⟩, hnorm⟩
  filter_upwards [exi_115, center_eq_comap_1] with s hs hcs
  obtain ⟨h_loc_7661, hlo_168, dif_105⟩ := hcs
  obtain ⟨μ, hμ, hIs⟩ := hI s hs
  have h_le_2894 := hy (s ^ N)
  have h_loc_24028 := (hC' s hs.1).2
  have hκ : (s ^ (-e) : ℂ) = (μ : ℂ)⁻¹ := by rw [zpow_neg, hμ]
  have hκ' : (s ^ (-e) : ℂ) = ((μ⁻¹ : ℂˣ) : ℂ) := by rw [Units.val_inv_eq_inv_val, hκ]
  have h_ne_zero_17 := fun l => (wed_100 s hs l).2
  have h₀ := h_ne_zero_17 0
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  have h₁ := h_ne_zero_17 1
  simp only [sub_self, zero_smul, one_smul, zero_add] at h₁
  have hv1 : v (s, 1) = u s := meromorphic_pullback_relation transfer_definable_iff_from_distinguished_model h_loc_24028 hk hg' hd h₁ h_loc_7661
  have h_ne_zero_173 : (v (s, 0)).eval_weighted_homogeneous_scale (s ^ (-e)) = y (s ^ N) := by
    rw [hκ]
    refine meromorphic_pullback_relation transfer_definable_iff_from_distinguished_model h_le_2894.1 hk hg' hd (ordered_family_iso_transports_parameters cl tr hk hg' h_le_2894.1 h_loc_24028 hIs ?_) h_le_2894.2.1
    rw [hμ]
    exact h₀
  have aev_102 : ∀ l, (((v (s, l)).eval_weighted_homogeneous_scale (s ^ (-e))).RelatedMatrixImages ↔ (v (s, l)).RelatedMatrixImages) ∧
      (((v (s, l)).eval_weighted_homogeneous_scale (s ^ (-e))).Num_100 ↔ (v (s, l)).Num_100) := fun l => by
    rw [hκ']
    exact ⟨(tr k d n μ⁻¹ (v (s, l)) hk).1, (tr k d n μ⁻¹ (v (s, l)) hk).2.1⟩
  have hp0 : ∀ i, (v (s, 0)).2 i = (z i s, w i s) := fun i => by
    have h := congrArg (fun x : analytic_family_type k d n => x.2 i) h_ne_zero_173
    simp only [analytic_family_type.eval_weighted_homogeneous_scale] at h
    have hs' : (s ^ e) * s ^ (-e) = 1 := by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hs.2)]
    simp only [z, w, ← h, ← mul_assoc, ← mul_pow, hs', one_pow, one_mul]
  have mat_106 : ∀ l i, (v (s, l)).2 i = (1 - l) • (z i s, w i s) + l • (u s).2 i := fun l i => by
    rw [← hp0, ← hv1]
    exact affine_family_coordinate_interpolation l (h_ne_zero_17 l) h₀ h₁ i
  have hinj : ∀ l, Function.Injective (v (s, l)).2 := fun l i j hij => by
    by_contra eva_108
    apply dif_105 i j eva_108
    rw [mat_106 l i, mat_106 l j] at hij
    have e₁ := congrArg Prod.fst hij
    have e₂ := congrArg Prod.snd hij
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
    linear_combination (((u s).2 i).2 - ((u s).2 j).2 - (w i s - w j s)) * e₁ +
      (z i s - z j s - (((u s).2 i).1 - ((u s).2 j).1)) * e₂
  have h_loc_8825 : (v (s, 0)).Num_100 := (aev_102 0).2.1 (h_ne_zero_173 ▸ h_le_2894.2.2.1)
  refine ⟨fun l => ⟨continuous_at_weighted_scale (κ := fun p => p.1 ^ (-e))
      (((h_loc_2581 (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl) (wed_100 s hs l).1,
    (aev_102 l).1.2 ⟨(ArithmeticProducts.plane_coordinate_condition.related_images_iff_integral cl admissible_polynomial_family_estimate nm h_loc_24028.1 hk hg' (h_ne_zero_17 l).1).2 (h_mem_1899 s hs).1, hinj l⟩⟩,
    ?_, h_ne_zero_173, by rw [← hv1], hlo_168⟩
  exact (analytic_family_along_affine_line transfer_definable_iff_from_distinguished_model h_loc_24028 hk hg' hd (v := fun l => v (s, l)) h_ne_zero_17 h_loc_8825).subset fun l hl h =>
    hl ((aev_102 l).2.2 h)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
