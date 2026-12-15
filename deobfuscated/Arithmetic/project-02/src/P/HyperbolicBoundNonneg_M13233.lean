import P.ModelLiftingPrinciples_M40020

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma differentiable_point_germ_mul_1 {U : BoundaryClosedFlags X n} {f g : X → ℂ} (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma differentiable_point_germ_congr_2 {U : BoundaryClosedFlags X n} {f g : X → ℂ} (hf : U.DifferentiablePointGerm f) (h : EqOn f g U.Ω) : U.DifferentiablePointGerm g :=
  fun O σ hσ => (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

private lemma exists_simultaneous_nonvanishing (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {g : X → ℂ}
    (hg : U.DifferentiablePointGerm g) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) (h_arg_8244 : g x₀ ≠ 0) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    ∃ x ∈ U.Ω, g x ≠ 0 ∧ MvPolynomial.eval (U.p x) Q ≠ 0 := by
  obtain ⟨O, σ, hσ, h_loc_13692, h_loc_12867, hdiff⟩ := ((exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU).2.2.2.2.1 g).1 hg x₀ hx₀
  have hW : IsOpen (O ∩ (g ∘ σ) ⁻¹' {0}ᶜ) := hdiff.continuousOn.isOpen_inter_preimage hσ.1 isOpen_compl_singleton
  obtain ⟨r, hr, h_loc_1937⟩ := Metric.isOpen_iff.1 hW (U.p x₀) ⟨h_loc_13692, by simpa [h_loc_12867] using h_arg_8244⟩
  by_contra eva_108
  push Not at eva_108
  apply hQ
  refine MvPolynomial.funext_set (fun i => ball (U.p x₀ i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr)) fun ξ hξ => ?_
  rw [← ball_pi _ hr] at hξ
  obtain ⟨h_mem_1303, h_arg_11275⟩ := h_loc_1937 hξ
  have h_loc_19902 := hσ.2.2 ξ h_mem_1303
  simpa [h_loc_19902.2] using eva_108 (σ ξ) h_loc_19902.1 h_arg_11275

private lemma continuous_extension_from_dense_subset {X' : Type} [TopologicalSpace X'] {Ω S : Set X} {π : X' → X}
    (hπ : IsCoveringMapOn π Ω) {F : X' → ℝ} {G : X → ℝ} (hF : ContinuousOn F (π ⁻¹' Ω)) (hG : ContinuousOn G Ω)
    (hS : S ⊆ Ω) (hd : Ω ⊆ closure S)
    (h : ∀ x ∈ S, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x) :
    ∀ x ∈ Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x := by
  classical
  intro x hx A hA
  obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hπ x hx
  let T : X → X' → X' := fun y z =>
    if hy : y ∈ W then if hz : π z ∈ W then (H.symm (⟨y, hy⟩, (H ⟨z, hz⟩).2)).1 else z else z
  have h_mem_292 : ∀ y ∈ W, ∀ z, π z ∈ W → π (T y z) = y := by
    intro y hy z hz
    simp only [T, hy, hz, ↓reduceDIte]
    rw [← hH]
    simp
  have h_loc_8028 : ∀ z, π z ∈ W → T (π z) z = z := by
    intro z hz
    simp only [T, hz, ↓reduceDIte]
    have : (⟨π z, hz⟩ : W) = (H ⟨z, hz⟩).1 := Subtype.ext (hH ⟨z, hz⟩).symm
    rw [this]
    simp
  have h_inj_39 : ∀ y ∈ W, ∀ z z', π z = x → π z' = x → T y z = T y z' → z = z' := by
    intro y hy z z' hz hz' he
    have h_mem_2367 : π z ∈ W := hz ▸ hxW
    have h_mem_1436 : π z' ∈ W := hz' ▸ hxW
    simp only [T, hy, h_mem_2367, h_mem_1436, ↓reduceDIte] at he
    have h2 : (H ⟨z, h_mem_2367⟩).2 = (H ⟨z', h_mem_1436⟩).2 := by
      have := congrArg (fun w => (H w).2) (Subtype.ext he :
        (H.symm (⟨y, hy⟩, (H ⟨z, h_mem_2367⟩).2) : π ⁻¹' W) = H.symm (⟨y, hy⟩, (H ⟨z', h_mem_1436⟩).2))
      simpa using this
    have h1 : (H ⟨z, h_mem_2367⟩).1 = (H ⟨z', h_mem_1436⟩).1 := Subtype.ext (by rw [hH, hH]; simp [hz, hz'])
    exact congrArg Subtype.val (H.injective (Prod.ext h1 h2))
  have h_cont_109 : ∀ z, π z ∈ W → ContinuousOn (fun y => T y z) W := by
    intro z hz
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun y => T y z) = fun y : W => (H.symm (y, (H ⟨z, hz⟩).2)).1 := by
      funext y
      simp [T, hz]
    rw [this]
    fun_prop
  have hψ : ContinuousOn (fun y => ∑ z ∈ A, F (T y z)) (W ∩ Ω) := by
    refine continuousOn_finsetSum A fun z hz => ?_
    have h_mem_2367 : π z ∈ W := (hA z hz) ▸ hxW
    refine hF.comp ((h_cont_109 z h_mem_2367).mono inter_subset_left) fun y hy => ?_
    show π (T y z) ∈ Ω
    rw [h_mem_292 y hy.1 z h_mem_2367]
    exact hy.2
  have nonvanishing_on_closed_ball_of_frequently : x ∈ closure (W ∩ S) := hW.inter_closure ⟨hxW, hd hx⟩
  have key := ContinuousWithinAt.closure_le (f := fun y => ∑ z ∈ A, F (T y z)) (g := G) nonvanishing_on_closed_ball_of_frequently
    ((hψ x ⟨hxW, hx⟩).mono fun y hy => ⟨hy.1, hS hy.2⟩) ((hG x hx).mono fun y hy => hS hy.2) (by
      intro y hy
      rw [← Finset.sum_image (f := F) (g := fun z => T y z)
        fun z hz z' hz' he => h_inj_39 y hy.1 z z' (hA z hz) (hA z' hz') he]
      refine h y hy.2 _ fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact h_mem_292 y hy.1 z ((hA z hz) ▸ hxW))
  have hfix : ∀ z ∈ A, T x z = z := fun z hz => by
    have := h_loc_8028 z ((hA z hz) ▸ hxW)
    rwa [hA z hz] at this
  calc ∑ z ∈ A, F z = ∑ z ∈ A, F (T x z) := Finset.sum_congr rfl fun z hz => by rw [hfix z hz]
    _ ≤ G x := key

private lemma hyperbolic_bound_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma norm_sq_le_coordinate_bound (ξ : Space_1 n) : ‖ξ‖ ^ 2 ≤ exists_bounded_radical_certificate ξ := by
  have h : ‖ξ‖ ≤ √(exists_bounded_radical_certificate ξ) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [← abs_norm]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i))
  calc ‖ξ‖ ^ 2 ≤ √(exists_bounded_radical_certificate ξ) ^ 2 := by gcongr
    _ = exists_bounded_radical_certificate ξ := Real.sq_sqrt (hyperbolic_bound_nonneg ξ)

private lemma quadratic_radical_bound (ξ h_loc_13854 : Space_1 n) {r : ℝ} (hr : 0 < r) :
    max 1 (‖ξ - h_loc_13854‖ / r) ^ (2 * 1) ≤ (1 + 2 * (1 + exists_bounded_radical_certificate h_loc_13854) / r ^ 2) * (1 + exists_bounded_radical_certificate ξ) := by
  have h1 := norm_sq_le_coordinate_bound ξ
  have h2 := norm_sq_le_coordinate_bound h_loc_13854
  have hn := hyperbolic_bound_nonneg ξ
  have hn₀ := hyperbolic_bound_nonneg h_loc_13854
  have ht : ‖ξ - h_loc_13854‖ ^ 2 ≤ 2 * exists_bounded_radical_certificate ξ + 2 * exists_bounded_radical_certificate h_loc_13854 := by
    have := norm_sub_le ξ h_loc_13854
    nlinarith [mul_self_le_mul_self (norm_nonneg _) this, sq_nonneg (‖ξ‖ - ‖h_loc_13854‖)]
  have hm : max 1 (‖ξ - h_loc_13854‖ / r) ^ (2 * 1) ≤ 1 + ‖ξ - h_loc_13854‖ ^ 2 / r ^ 2 := by
    rcases le_total 1 (‖ξ - h_loc_13854‖ / r) with h | h
    · rw [max_eq_right h, show 2 * 1 = 2 from rfl, div_pow]
      linarith
    · rw [max_eq_left h]
      norm_num
      positivity
  have h3 : 2 * exists_bounded_radical_certificate ξ + 2 * exists_bounded_radical_certificate h_loc_13854 ≤ 2 * (1 + exists_bounded_radical_certificate h_loc_13854) * (1 + exists_bounded_radical_certificate ξ) := by nlinarith
  have h4 : (2 * exists_bounded_radical_certificate ξ + 2 * exists_bounded_radical_certificate h_loc_13854) / r ^ 2 ≤ 2 * (1 + exists_bounded_radical_certificate h_loc_13854) * (1 + exists_bounded_radical_certificate ξ) / r ^ 2 := by gcongr
  have h5 : ‖ξ - h_loc_13854‖ ^ 2 / r ^ 2 ≤ (2 * exists_bounded_radical_certificate ξ + 2 * exists_bounded_radical_certificate h_loc_13854) / r ^ 2 := by gcongr
  calc _ ≤ 1 + ‖ξ - h_loc_13854‖ ^ 2 / r ^ 2 := hm
    _ ≤ 1 + 2 * (1 + exists_bounded_radical_certificate h_loc_13854) * (1 + exists_bounded_radical_certificate ξ) / r ^ 2 := by linarith
    _ ≤ _ := by
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith

private lemma finite_pullback_fiber {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {e : ℕ} (hπ : U.Isc_100 π e) (ξ : Space_1 n) : ((U.pull π).exists_nearby_value_with_bounded_finset ξ).Finite :=
  (hU.2.2.2 ξ).preimage' fun y hy => Set.finite_of_encard_eq_coe (hπ.2 y hy.1)

private lemma exists_uniform_germ_bound (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {U V : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) (hV : V.radial_contraction_condition)
    (h_ne_zero_681 : V.Ω.Nonempty) (hVU : V.Ω ⊆ U.Ω) {ι : Type} [Fintype ι] {k : ι → X → ℂ} (hk : ∀ i, V.DifferentiablePointGerm (k i)) :
    ∃ (K : Set (Space_1 n)) (C : ℝ), BoundedLieWordFunctional U.Δ K ∧ 0 ≤ C ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
      (e : ℕ) (b : ℝ), U.Isc_100 π e → V.Isc_100 π e → 0 ≤ b → ∀ f : X' → ℂ, (V.pull π).DifferentiablePointGerm f →
      (∃ c : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * sq_le_sum_norm_pow_sq k (π z) ≤ c * (1 + exists_bounded_radical_certificate (V.p (π z)))) →
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).exists_nearby_value_with_bounded_finset ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ V.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        (∑ z ∈ A, ‖f z‖ ^ 2) * sq_le_sum_norm_pow_sq k x ≤ C * b * (1 + exists_bounded_radical_certificate (V.p x)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := h_ne_zero_681
  set h_loc_13854 := V.p x₀
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball h_loc_13854 ε ⊆ {ξ | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) h_loc_13854 (hV.2.1 x₀ hx₀)
  set r := ε / 2 with h_arg_1849
  have hr : 0 < r := by positivity
  have hrε : closedBall h_loc_13854 r ⊆ ball h_loc_13854 ε := closedBall_subset_ball (by rw [h_arg_1849]; linarith)
  obtain ⟨σ, hσ, hbij⟩ := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X V hV).2.2.1 (ball h_loc_13854 ε) isOpen_ball (convex_ball _ _) hball
  have hUp : ContinuousOn U.p U.Ω := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU).1
  have h_cont_5 : ∀ i, ContinuousOn (fun ξ => PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k (σ i ξ)) (ball h_loc_13854 ε) := fun i => by
    simp only [PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]
    exact continuousOn_finsetSum _ fun j _ => ((hk j _ _ (hσ i)).continuousOn.norm.pow 2)
  choose M hM using fun i => (isCompact_closedBall h_loc_13854 r).exists_bound_of_continuousOn ((h_cont_5 i).mono hrε)
  set transform_compatible := ∑ i, |M i|
  have h_loc_6215 : ∀ i, ∀ ξ ∈ closedBall h_loc_13854 r, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k (σ i ξ) ≤ transform_compatible := fun i ξ hξ =>
    calc _ ≤ ‖PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k (σ i ξ)‖ := Real.le_norm_self _
      _ ≤ M i := hM i ξ hξ
      _ ≤ |M i| := le_abs_self _
      _ ≤ transform_compatible := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h_le_8584 : 0 ≤ transform_compatible := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmem : ∀ i, ∀ ξ ∈ closedBall h_loc_13854 r, σ i ξ ∈ V.Ω := fun i ξ hξ => ((hσ i).2.2 ξ (hrε hξ)).1
  set K := ⋃ i, (fun ξ => U.p (σ i ξ)) '' closedBall h_loc_13854 r
  set C₁ := 1 + 2 * (1 + exists_bounded_radical_certificate h_loc_13854) / r ^ 2
  have hC₁ : 0 ≤ C₁ := by have := hyperbolic_bound_nonneg h_loc_13854; positivity
  refine ⟨K, V.finrank_adjoin_le_card_of_galois_labels * transform_compatible * C₁, ⟨isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    (hUp.comp ((hσ i).2.1.mono hrε) fun ξ hξ => hVU (hmem i ξ hξ)), ?_⟩, by positivity, ?_⟩
  · intro ξ hξ
    obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hξ
    exact hU.2.1 _ (hVU (hmem i η hη))
  intro X' _ π e b hcU h_mem_256 hb f hf ⟨c, hc⟩ hK x hx A hA
  have hcov := exists_bihomogeneous_coordinates.cover n X X' V π e hV h_mem_256
  let g : ι → X' → ℂ := fun i z => if π z ∈ V.Ω then f z * k i (π z) else 0
  have h_mem_673 : ∀ z, π z ∈ V.Ω → PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z = ‖f z‖ ^ 2 * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k (π z) := by
    intro z hz
    simp only [PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, g, hz, ite_true, norm_mul, mul_pow, Finset.mul_sum]
  have h_le_7786 : ∀ z, 0 ≤ PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z := fun z => hyperbolic_bound_nonneg _
  have hg : ∀ i, g i ∈ (V.pull π).derivation_coordinate_valuation (((1 : ℕ) : ℝ) • (V.pull π).α) := by
    intro i
    refine ⟨differentiable_point_germ_congr_2 (differentiable_point_germ_mul_1 hf (hcov.2.2.1 _ (hk i))) fun z hz => ?_, fun z hz => by simp [g, show π z ∉ V.Ω from hz], |c|,
      fun z hz => ?_⟩
    · simp only [g, show π z ∈ V.Ω from hz, ite_true]
      rfl
    · have hz' : π z ∈ V.Ω := hz
      have h1 : ‖g i z‖ ^ 2 ≤ PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z :=
        Finset.single_le_sum (f := fun j => ‖g j z‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp ((((1 : ℕ) : ℝ) • (V.pull π).α) z) = 1 + exists_bounded_radical_certificate (V.p (π z)) := by
        simp only [Nat.cast_one, one_smul, BoundaryClosedFlags.α, BoundaryClosedFlags.pull, Function.comp]
        exact Real.exp_log (by have := hyperbolic_bound_nonneg (V.p (π z)); positivity)
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
      have := hyperbolic_bound_nonneg (V.p (π z))
      calc ‖g i z‖ ^ 2 ≤ PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z := h1
        _ = ‖f z‖ ^ 2 * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k (π z) := h_mem_673 z hz'
        _ ≤ c * (1 + exists_bounded_radical_certificate (V.p (π z))) := hc z hz'
        _ ≤ |c| * (1 + exists_bounded_radical_certificate (V.p (π z))) := by gcongr; exact le_abs_self c
  have hB := exists_bihomogeneous_coordinates.bernstein n X' (V.pull π) ι g 1 h_loc_13854 r (V.finrank_adjoin_le_card_of_galois_labels * transform_compatible * b) hcov.1 hg hr (fun ξ hξ => by
    refine ⟨hball (hrε hξ), ?_⟩
    have hlo_133 : (V.pull π).exists_nearby_value_with_bounded_finset ξ = ⋃ i, π ⁻¹' {σ i ξ} := by
      ext z
      simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, BoundaryClosedFlags.pull, mem_inter_iff, mem_preimage, mem_iUnion, mem_singleton_iff,
        Function.comp]
      constructor
      · rintro ⟨hz, h_loc_15105⟩
        obtain ⟨i, -, hi⟩ := (hbij ξ (hrε hξ)).surjOn (show π z ∈ V.exists_nearby_value_with_bounded_finset ξ from ⟨hz, h_loc_15105⟩)
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact (hbij ξ (hrε hξ)).mapsTo (mem_univ i)
    have hfin : ∀ i, (π ⁻¹' {σ i ξ}).Finite := fun i => Set.finite_of_encard_eq_coe (h_mem_256.2 _ (hmem i ξ hξ))
    rw [hlo_133, finsum_mem_iUnion (fun i j hij => Disjoint.preimage π (disjoint_singleton.2 fun h =>
      hij ((hbij ξ (hrε hξ)).injOn (mem_univ _) (mem_univ _) h))) hfin, finsum_eq_sum_of_fintype]
    calc ∑ i, ∑ᶠ z ∈ π ⁻¹' {σ i ξ}, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z ≤ ∑ _i : Fin V.finrank_adjoin_le_card_of_galois_labels, transform_compatible * b := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hy := hmem i ξ hξ
          have hF := finite_pullback_fiber hU hcU (U.p (σ i ξ))
          have h_loc_7226 := hK (U.p (σ i ξ)) (mem_iUnion.2 ⟨i, mem_image_of_mem _ hξ⟩)
          rw [finsum_mem_eq_finite_toFinset_sum _ hF] at h_loc_7226
          rw [finsum_mem_eq_finite_toFinset_sum _ (hfin i)]
          have hsum : ∑ z ∈ (hfin i).toFinset, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z =
              (∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2) * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k (σ i ξ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            rw [h_mem_673 z (hz' ▸ hy), hz']
          have hle : ∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2 ≤ b := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity) h_loc_7226
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            exact hF.mem_toFinset.2 ⟨show π z ∈ U.Ω from hz' ▸ hVU hy, by show U.p (π z) = U.p (σ i ξ); rw [hz']⟩
          rw [hsum, mul_comm transform_compatible b]
          exact mul_le_mul hle (h_loc_6215 i ξ hξ) (hyperbolic_bound_nonneg _) hb
      _ = V.finrank_adjoin_le_card_of_galois_labels * transform_compatible * b := by simp [Finset.sum_const, mul_assoc])
  have h_loc_22650 := finite_pullback_fiber hV h_mem_256 (V.p x)
  have hx' := hB (V.p x)
  rw [finsum_mem_eq_finite_toFinset_sum _ h_loc_22650] at hx'
  have hA' : ∑ z ∈ A, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z ≤ ∑ z ∈ h_loc_22650.toFinset, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => h_loc_22650.mem_toFinset.2
      ⟨show π z ∈ V.Ω from (hA z hz).symm ▸ hx, by simp [BoundaryClosedFlags.pull, Function.comp, hA z hz]⟩)
      fun z _ _ => h_le_7786 z
  have h_mem_1180 : ∑ z ∈ A, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z = (∑ z ∈ A, ‖f z‖ ^ 2) * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [h_mem_673 z ((hA z hz).symm ▸ hx), hA z hz]
  have hMb : 0 ≤ (V.finrank_adjoin_le_card_of_galois_labels : ℝ) * transform_compatible * b := by positivity
  calc (∑ z ∈ A, ‖f z‖ ^ 2) * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k x = ∑ z ∈ A, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq g z := h_mem_1180.symm
    _ ≤ V.finrank_adjoin_le_card_of_galois_labels * transform_compatible * b * max 1 (‖V.p x - h_loc_13854‖ / r) ^ (2 * 1) := hA'.trans hx'
    _ ≤ V.finrank_adjoin_le_card_of_galois_labels * transform_compatible * b * (C₁ * (1 + exists_bounded_radical_certificate (V.p x))) := by gcongr; exact quadratic_radical_bound _ _ hr
    _ = V.finrank_adjoin_le_card_of_galois_labels * transform_compatible * C₁ * b * (1 + exists_bounded_radical_certificate (V.p x)) := by ring

private def extended_coordinate (ξ : Space_1 n) (l : Option (Fin n)) : ℂ := l.elim 1 ξ

private lemma extended_coordinate_weight (ξ : Space_1 n) : exists_bounded_radical_certificate (extended_coordinate ξ) = 1 + exists_bounded_radical_certificate ξ := by
  simp [exists_bounded_radical_certificate, extended_coordinate, Fintype.sum_option]

private lemma product_coordinate_weight {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    exists_bounded_radical_certificate (fun q : ι × κ => u q.1 * v q.2) = exists_bounded_radical_certificate u * exists_bounded_radical_certificate v := by
  rw [exists_bounded_radical_certificate, exists_bounded_radical_certificate, exists_bounded_radical_certificate, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [mul_pow]

private lemma quadratic_size_mul_const {ι : Type} [Fintype ι] (u : ι → ℂ) (c : ℂ) :
    exists_bounded_radical_certificate (fun i => u i * c) = exists_bounded_radical_certificate u * ‖c‖ ^ 2 := by
  simp [exists_bounded_radical_certificate, mul_pow, Finset.sum_mul]

theorem continuous_measure_principle_1 : geometric_test_condition := by
  intro exists_bihomogeneous_coordinates n X _ U L hU hL
  obtain ⟨B, B', ⟨valuation_algebra_map, eval_optional_coordinate, h_le_6360, hA⟩, ⟨degree_weight_3, SeparatingCoordinateFamily, h_loc_4403, hB⟩, rfl⟩ := hL
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have orbit_height := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X U hU.1
  have h_loc_8805 := exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1
  obtain ⟨k₀, hk₀⟩ : ∃ k, eval_optional_coordinate k x₀ ≠ 0 := by
    by_contra! h0
    have := (hA x₀ hx₀).1
    simp [PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate, h0] at this
  have exists_mvpolynomial_of_bivariate : ∀ l : Option (Fin n), U.is_differentiable_function fun x => extended_coordinate (U.p x) l := by
    intro l
    refine orbit_height.2.2.1 _ _ (orbit_height.1 (l.elim 1 MvPolynomial.X)) fun x _ => ?_
    cases l <;> simp [extended_coordinate]
  set W : Fin valuation_algebra_map × Option (Fin n) → X → ℂ := fun q x => eval_optional_coordinate q.1 x * extended_coordinate (U.p x) q.2 with h_loc_14994
  have h_loc_5916 : ∀ q, U.is_differentiable_function (W q) := fun q => (orbit_height.2.1 _ _ (h_le_6360 q.1) (exists_mvpolynomial_of_bivariate q.2)).2
  have h_loc_10296 : ∀ x, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq W x = PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq eval_optional_coordinate x * (1 + exists_bounded_radical_certificate (U.p x)) := fun x => by
    simp only [PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, W]
    rw [product_coordinate_weight (fun k => eval_optional_coordinate k x) (extended_coordinate (U.p x)), extended_coordinate_weight]
  have hind : U.Indep (W ∘ fun i => (k₀, some i)) (W (k₀, none)) := by
    intro Q hQ
    obtain ⟨x, hx, hgx, hQx⟩ := exists_simultaneous_nonvanishing exists_bihomogeneous_coordinates hU.1 (h_le_6360 k₀).1 hx₀ hk₀ hQ
    refine ⟨x, hx, by simpa [W, extended_coordinate] using hgx, ?_⟩
    convert hQx using 3
    funext i
    simp [W, extended_coordinate, hgx]
  obtain ⟨V, J, h, analytic_matrix_data, hV, h_loc_3725, h_ne_zero_518⟩ :=
    exists_bihomogeneous_coordinates.homogeneous_ideal_dependence n X U (Fin valuation_algebra_map × Option (Fin n)) W (k₀, none) (fun i => (k₀, some i)) hU h_loc_5916 hind
  obtain ⟨h_loc_5034, h_ne_zero_681, ⟨h', h_loc_8059, h_loc_21031, -⟩, hUV, -⟩ := id hV
  have hVU : V.Ω ⊆ U.Ω := by rw [h_loc_21031]; exact fun x hx => hx.1
  set k : Fin degree_weight_3 × Option (Fin n) → X → ℂ := fun q x => SeparatingCoordinateFamily q.1 x * extended_coordinate (U.p x) q.2 * (h x)⁻¹ with h_arg_1200
  have hk : ∀ q, V.DifferentiablePointGerm (k q) := fun q => by
    have h_loc_4010 := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X V h_loc_5034
    have hinv : V.is_differentiable_function h⁻¹ := h_loc_4010.2.2.2.2.1 h (hUV h h_loc_3725) fun x hx => (h_ne_zero_518 x hx).1
    exact ((h_loc_4010.2.1 _ _ (h_loc_4010.2.1 _ _ (hUV _ (h_loc_4403 q.1)) (hUV _ (exists_mvpolynomial_of_bivariate q.2))).2 hinv).2).1
  have h_cont_5 : ∀ x, PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k x = PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq SeparatingCoordinateFamily x * (1 + exists_bounded_radical_certificate (U.p x)) * (‖h x‖ ^ 2)⁻¹ := fun x => by
    simp only [PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq, k]
    rw [quadratic_size_mul_const (fun q : Fin degree_weight_3 × Option (Fin n) => SeparatingCoordinateFamily q.1 x * extended_coordinate (U.p x) q.2) (h x)⁻¹,
      product_coordinate_weight (fun j => SeparatingCoordinateFamily j x) (extended_coordinate (U.p x)), extended_coordinate_weight, norm_inv, inv_pow]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ x ∈ U.Ω, Real.exp ((B - B') x) = PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq eval_optional_coordinate x / PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq SeparatingCoordinateFamily x := fun x hx => by
    rw [Pi.sub_apply, (hA x hx).2, (hB x hx).2, Real.exp_sub, Real.exp_log (hA x hx).1, Real.exp_log (hB x hx).1]
  obtain ⟨K, C, hK, analytic_geometry, hbound⟩ := exists_uniform_germ_bound exists_bihomogeneous_coordinates hU.1 h_loc_5034 h_ne_zero_681 hVU hk
  refine ⟨K, C * max analytic_matrix_data 0, hK, ?_⟩
  intro X' _ π e b hcov hb f hf h_le_5319
  obtain ⟨hfhol, -, c, hc⟩ := hf
  have hch := (exists_bihomogeneous_coordinates.change n X U V J hU hV).2.2.2 X' π e hcov
  have hbdd : ∃ c' : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq k (π z) ≤ c' * (1 + exists_bounded_radical_certificate (V.p (π z))) := by
    refine ⟨max c 0 * analytic_matrix_data, fun z hz => ?_⟩
    have h_loc_11508 := hVU hz
    obtain ⟨log_height_linear_family, height_linear_forms_le, -⟩ := h_ne_zero_518 (π z) hz
    have h_ne_zero_861 := (hA _ h_loc_11508).1
    have hB0 := (hB _ h_loc_11508).1
    have hP : 0 < 1 + exists_bounded_radical_certificate (U.p (π z)) := by linarith [hyperbolic_bound_nonneg (U.p (π z))]
    have hH : 0 < ‖h (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 log_height_linear_family) 2
    have hf2 : ‖f z‖ ^ 2 ≤ max c 0 * (PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq eval_optional_coordinate (π z) / PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq SeparatingCoordinateFamily (π z)) := by
      have := hc z h_loc_11508
      rw [Function.comp_apply, parabolic_lie_automorphism_exp_of_nilpotent_ad _ h_loc_11508] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [h_cont_5, h_loc_10296] at *
    calc ‖f z‖ ^ 2 * (PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq SeparatingCoordinateFamily (π z) * (1 + exists_bounded_radical_certificate (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹)
        ≤ max c 0 * (PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq eval_optional_coordinate (π z) / PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq SeparatingCoordinateFamily (π z)) *
          (PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq SeparatingCoordinateFamily (π z) * (1 + exists_bounded_radical_certificate (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hf2 (by positivity)
      _ = max c 0 * (PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq eval_optional_coordinate (π z) * (1 + exists_bounded_radical_certificate (U.p (π z)))) / ‖h (π z)‖ ^ 2 := by
          field_simp
      _ ≤ max c 0 * (analytic_matrix_data * (‖h (π z)‖ ^ 2 * (1 + exists_bounded_radical_certificate (V.p (π z))))) / ‖h (π z)‖ ^ 2 := by
          gcongr
      _ = max c 0 * analytic_matrix_data * (1 + exists_bounded_radical_certificate (V.p (π z))) := by
          field_simp
  have hV' := hbound X' π e b hcov hch.1 hb f (hch.2.1 f hfhol) hbdd h_le_5319
  have positive_matrix_family_data := (exists_bihomogeneous_coordinates.cover n X X' U π e hU.1 hcov).1
  have h_loc_1247 : ∀ {r : ℕ} (Y : Fin r → X → ℂ), (∀ i, U.is_differentiable_function (Y i)) →
      ContinuousOn (PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq Y) U.Ω := fun Y hY => by
    have : ContinuousOn (fun x => ∑ i, ‖Y i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((h_loc_8805.2.2.2.2.2.1 (Y i) (hY i).1).norm).pow 2
    exact this
  have h_cont_83 : ContinuousOn (B - B') U.Ω :=
    (((h_loc_1247 eval_optional_coordinate h_le_6360).log fun x hx => (hA x hx).1.ne').sub ((h_loc_1247 SeparatingCoordinateFamily h_loc_4403).log fun x hx => (hB x hx).1.ne')).congr
      fun x hx => by simp [(hA x hx).2, (hB x hx).2]
  obtain ⟨y, hy⟩ := h_ne_zero_681
  have hy' : y ∈ {x ∈ U.Ω | h' x ≠ 0} := h_loc_21031 ▸ hy
  have h_loc_17519 : U.Ω ⊆ closure V.Ω := by
    rw [h_loc_21031]; exact (h_loc_8805.2.2.2.2.2.2.1 hU.2.isPreconnected h' h_loc_8059.1 ⟨y, hy'.1, hy'.2⟩).1
  refine continuous_extension_from_dense_subset hcov.1 (F := fun z => ‖f z‖ ^ 2)
    ((((exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X' (U.pull π) positive_matrix_family_data).2.2.2.2.2.1 f hfhol).norm).pow 2)
    (continuousOn_const.mul (h_cont_83.rexp)) hVU h_loc_17519 fun x hx A hA' => ?_
  have hxU := hVU hx
  obtain ⟨log_height_linear_family, -, hei_109⟩ := h_ne_zero_518 x hx
  have hs := hV' x hx A hA'
  have h_ne_zero_861 := (hA _ hxU).1
  have hB0 := (hB _ hxU).1
  have hP : 0 < 1 + exists_bounded_radical_certificate (U.p x) := by linarith [hyperbolic_bound_nonneg (U.p x)]
  have hH : 0 < ‖h x‖ ^ 2 := pow_pos (norm_pos_iff.2 log_height_linear_family) 2
  rw [h_cont_5] at hs
  rw [h_loc_10296] at hei_109
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad x hxU]
  set s := ∑ z ∈ A, ‖f z‖ ^ 2
  have h_loc_3918 : 0 ≤ C * b := mul_nonneg analytic_geometry hb
  have h1 : s * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq SeparatingCoordinateFamily x * (1 + exists_bounded_radical_certificate (U.p x)) ≤ C * b * ((1 + exists_bounded_radical_certificate (V.p x)) * ‖h x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hs hH.le
    field_simp at this
    nlinarith [this]
  have h2 : s * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq SeparatingCoordinateFamily x * (1 + exists_bounded_radical_certificate (U.p x)) ≤
      C * max analytic_matrix_data 0 * b * (PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq eval_optional_coordinate x * (1 + exists_bounded_radical_certificate (U.p x))) := by
    refine h1.trans ?_
    have : (1 + exists_bounded_radical_certificate (V.p x)) * ‖h x‖ ^ 2 ≤ max analytic_matrix_data 0 * (PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq eval_optional_coordinate x * (1 + exists_bounded_radical_certificate (U.p x))) := by
      rw [mul_comm]; exact hei_109.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc C * b * ((1 + exists_bounded_radical_certificate (V.p x)) * ‖h x‖ ^ 2) ≤ C * b * (max analytic_matrix_data 0 * (PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq eval_optional_coordinate x * (1 + exists_bounded_radical_certificate (U.p x)))) :=
          mul_le_mul_of_nonneg_left this h_loc_3918
      _ = _ := by ring
  rw [mul_div_assoc', le_div_iff₀ hB0]
  have h3 : s * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq SeparatingCoordinateFamily x * (1 + exists_bounded_radical_certificate (U.p x)) ≤
      C * max analytic_matrix_data 0 * b * PolynomialLinearAlgebra_1.sq_le_sum_norm_pow_sq eval_optional_coordinate x * (1 + exists_bounded_radical_certificate (U.p x)) := h2.trans_eq (by ring)
  exact le_of_mul_le_mul_right h3 hP

end w_arith.PolynomialLinearAlgebra_1.Order
