module
public import P.PeriodLatticeMapConjugation_M69482
public import P.PeriodPairComparisonBaseChange_M93000
public import P.ExistsRingEquivOverCountable_M91246
public import P.TranslatedXSumIdentity_M08502
public import P.EmbeddingMemAlgebraicClosure_M63585

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

private lemma exists_add_hom_lift_of_range {A B C : Type} [AddGroup A] [AddGroup B] [AddGroup C]
    (f : A →+ C) (g : B →+ C) (hg : Function.Injective g) (h : ∀ a, f a ∈ g.range) :
    ∃ φ : A →+ B, ∀ a, g (φ a) = f a := by
  choose φ hφ using fun a ↦ AddMonoidHom.mem_range.1 (h a)
  refine ⟨{ toFun := φ, map_zero' := hg ?_, map_add' := fun a b ↦ hg ?_ }, hφ⟩
  · rw [hφ, map_zero, map_zero]
  · rw [hφ, map_add f, map_add g, hφ, hφ]

open Classical in
private lemma algebraic_nonsingular_point_base_change {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ f.range) (hy : y ∈ f.range) :
    ∃ T, map_affine_points_1 f h T = .some x y hxy := by
  obtain ⟨a, rfl⟩ := RingHom.mem_range.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_range.1 hy
  subst h
  obtain ⟨_, e⟩ := map_affine_points_some_1 f rfl ((W.toAffine.map_nonsingular f.injective a b).1 hxy)
  exact ⟨_, e⟩

open Classical in
private lemma affine_point_period_comparison {K : Type} [Field K] (f : K →+* ℂ)
    {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ} (h : W.map f = V)
    (hF : sharp_szpiro_conjecture_3) {L : PeriodPair} (hL : is_period_pair V L) {Q : W.toAffine.Point}
    {w : ℂ} (hw : w ∉ L.lattice) (hQ : map_affine_points_1 f h Q = weierstrass_uniformization_point V L w) :
    f (point_x_coord Q) = weierstrass_uniformization_coordinate V L w := by
  obtain ⟨hns, e⟩ := uniformization_point_eq_some hF hL hw
  rw [e] at hQ
  cases Q with
  | zero =>
    have h0 : map_affine_points_1 f h (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hQ.symm.trans h0)).elim
  | some x y hxy =>
    obtain ⟨_, e'⟩ := map_affine_points_some_1 f h hxy
    exact (Point.some.inj (e'.symm.trans hQ)).1

open Classical in
private lemma period_pair_base_change (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : is_period_pair (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : ∃ T, map_affine_points_1 ι h T = weierstrass_uniformization_point _ L t := by
  by_cases h_le_2284 : t ∈ L.lattice
  · exact ⟨0, (map_zero _).trans ((eq_zero_iff_mem_lattice hF hL t).2 h_le_2284).symm⟩
  obtain ⟨hns, e⟩ := uniformization_point_eq_some hF hL h_le_2284
  rw [← nsmul_eq_mul] at ht
  have h_le_6114 : n • weierstrass_uniformization_point (W.map σ) L t = 0 :=
    (map_nsmul (uniformization_hom hF hL) n t).symm.trans ((eq_zero_iff_mem_lattice hF hL _).2 ht)
  rw [e] at h_le_6114 ⊢
  obtain ⟨hx, hy⟩ := torsion_point_bound_of_szpiro hU hF W σ hΔ hn hns h_le_6114
  exact algebraic_nonsingular_point_base_change ι h hns (mem_range_of_is_algebraic ι hx)
    (mem_range_of_is_algebraic ι hy)

open Classical in
private lemma weierstrass_base_change_automorphism {F : Type} [Field F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ) (τ : ℂ ≃+* ℂ)
    (hτ : (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ) (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hg : ∀ x, τ (ι x) = ι (g x)) (P : weierstrass_representation_space W) :
    map_affine_points_1 ι h (galois_action_on_points W g P) = map_affine_points_1 (τ : ℂ →+* ℂ) hτ (map_affine_points_1 ι h P) := by
  cases P with
  | zero =>
    change map_affine_points_1 ι h (galois_action_on_points W g 0) = map_affine_points_1 (τ : ℂ →+* ℂ) hτ (map_affine_points_1 ι h 0)
    simp only [map_zero]
  | some x y hxy =>
    obtain ⟨hQ, complex_auxiliary_function_1⟩ : ∃ hQ, galois_action_on_points W g (.some x y hxy) = .some (g x) (g y) hQ :=
      ⟨_, Point.map_some _ hxy⟩
    obtain ⟨h₁, e₁⟩ := map_affine_points_some_1 ι h hxy
    obtain ⟨h₂, e₂⟩ := map_affine_points_some_1 (τ : ℂ →+* ℂ) hτ h₁
    obtain ⟨h₃, e₃⟩ := map_affine_points_some_1 ι h hQ
    rw [complex_auxiliary_function_1, e₁, e₂, e₃]
    simp only [RingEquiv.coe_toRingHom, hg]

open Classical in
theorem period_pair_scaling (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) {L₁ L₂ : PeriodPair} (hL₁ : is_period_pair (W₁.map σ) L₁)
    (hL₂ : is_period_pair (W₂.map σ) L₂) {α : F} (hα : α ≠ 0)
    (hmul : ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice) :
    ∃ (φ : weierstrass_representation_space W₁ →+ weierstrass_representation_space W₂) (S : Finset (weierstrass_representation_space W₁)),
      (∀ T, T ∈ S ↔ T ≠ 0 ∧ φ T = 0) ∧
      (∀ g P, φ (galois_action_on_points W₁ g P) = galois_action_on_points W₂ g (φ P)) ∧
      ∀ P, φ P ≠ 0 → (∀ T ∈ S, point_x_coord P ≠ point_x_coord T) ∧
        point_x_coord (φ P) = (algebraMap F (AlgebraicClosure F) α)⁻¹ ^ 2 *
          (point_x_coord P + algebraMap F (AlgebraicClosure F) W₁.b₂ / 12 +
            ∑ T ∈ S, (point_x_coord (P + T) - point_x_coord T)) -
          algebraMap F (AlgebraicClosure F) W₂.b₂ / 12 := by
  obtain ⟨ι, hι⟩ : ∃ ι : AlgebraicClosure F →+* ℂ, ι.comp (algebraMap F _) = σ := by
    let : Algebra F ℂ := σ.toAlgebra
    exact ⟨_, (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).comp_algebraMap⟩
  have h_le_3730 : ∀ a, ι (algebraMap F _ a) = σ a := fun a ↦ RingHom.congr_fun hι a
  have hW : ∀ W : WeierstrassCurve F, (W.baseChange (AlgebraicClosure F)).map ι = W.map σ :=
    fun W ↦ by rw [WeierstrassCurve.baseChange, map_map, hι]
  have h₁ := hW W₁
  have h₂ := hW W₂
  have h_inj_10 := map_affine_points_injective ι h₁
  have h_inj_7 := map_affine_points_injective ι h₂
  obtain ⟨Ψ, hΨ⟩ := exists_point_hom_of_lattice_map hF hL₁ hL₂ hmul
  have hβ : IsAlgebraic ℚ (σ α) := (Algebra.IsAlgebraic.isAlgebraic α).algHom σ.toRatAlgHom
  obtain ⟨φ, hφ⟩ := exists_add_hom_lift_of_range (Ψ.comp (map_affine_points_1 ι h₁)) (map_affine_points_1 ι h₂) h_inj_7
    (period_pair_comparison_base_change hU hF W₁ W₂ hΔ₁ σ ι h₁ h₂ hL₁ hL₂ hβ hmul hΨ)
  simp only [AddMonoidHom.comp_apply] at hφ
  have h_ne_zero_1056 : σ α ≠ 0 := (map_ne_zero σ).2 hα
  obtain ⟨L', hL', -, -, -⟩ := exists_scaled_period_pair L₂ h_ne_zero_1056
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := exists_period_representatives hle
  obtain ⟨n, hn, h_loc⟩ := exists_period_lattice_multiplier hle
  have exists_det_difference_representation : ∀ P z, map_affine_points_1 ι h₁ P = weierstrass_uniformization_point _ L₁ z → (φ P = 0 ↔ z ∈ L'.lattice) := by
    intro P z hz
    rw [← map_eq_zero_iff _ h_inj_7, hφ, hz, hΨ, eq_zero_iff_mem_lattice hF hL₂, hL']
  have h_loc_24305 : ∀ z t, z - t ∈ L₁.lattice →
      weierstrass_uniformization_point (W₁.map σ) L₁ z = weierstrass_uniformization_point _ L₁ t := by
    intro z t h
    have e := weierstrass_map_add hF hL₁ (z - t) t
    rwa [sub_add_cancel, (eq_zero_iff_mem_lattice hF hL₁ _).2 h, zero_add] at e
  have : Nonempty (weierstrass_representation_space W₁) := ⟨0⟩
  choose! T hT using fun t (ht : t ∈ s) ↦
    period_pair_base_change hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (h_loc t (hs.2.1 t ht).1)
  have h_inj_39 : Set.InjOn T s := by
    intro t ht t' ht' e
    apply hs.2.2.1 t ht t' ht'
    have e₂ : weierstrass_uniformization_point (W₁.map σ) L₁ t = weierstrass_uniformization_point _ L₁ t' := by
      rw [← hT t ht, ← hT t' ht', e]
    rw [← eq_zero_iff_mem_lattice hF hL₁]
    have e₃ := weierstrass_map_add hF hL₁ (t - t') t'
    rw [sub_add_cancel, e₂] at e₃
    exact add_right_cancel (e₃.symm.trans (zero_add _).symm)
  have hS : ∀ Q, Q ∈ s.image T ↔ Q ≠ 0 ∧ φ Q = 0 := by
    intro Q
    constructor
    · intro hQ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      refine ⟨fun h0 ↦ (hs.2.1 t ht).2 ?_, (exists_det_difference_representation _ t (hT t ht)).2 (hs.2.1 t ht).1⟩
      rw [← eq_zero_iff_mem_lattice hF hL₁, ← hT t ht, h0, map_zero]
    · rintro ⟨h0, h_le_170⟩
      obtain ⟨z, hz⟩ := uniformization_surjective hF hL₁ (map_affine_points_1 ι h₁ Q)
      have h_loc_20203 := (exists_det_difference_representation Q z hz.symm).1 h_le_170
      rcases hs.2.2.2 z h_loc_20203 with hz₁ | ⟨t, ht, hzt⟩
      · exact absurd (h_inj_10 (by rw [← hz, (eq_zero_iff_mem_lattice hF hL₁ z).2 hz₁, map_zero]))
          h0
      · exact Finset.mem_image.2 ⟨t, ht, h_inj_10 (by rw [hT t ht, ← hz, h_loc_24305 z t hzt])⟩
  have h_lt_676 : ∀ Q ∈ s.image T, -Q ∈ s.image T := by
    intro Q hQ
    rw [hS] at hQ ⊢
    exact ⟨neg_ne_zero.2 hQ.1, by rw [map_neg, hQ.2, neg_zero]⟩
  refine ⟨φ, s.image T, hS, ?_, ?_⟩
  ·
    intro g P
    have : CharZero (AlgebraicClosure F) := ι.charZero
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
    obtain ⟨τ, hτ⟩ := exists_ring_equiv_over_countable ι (ι.comp (g : AlgebraicClosure F →+* _))
    have h_loc_21455 : ∀ a, τ (σ a) = σ a := fun a ↦ by
      rw [← h_le_3730, hτ, RingHom.comp_apply]
      exact congrArg ι (g.commutes a)
    have tau_le : ∀ W : WeierstrassCurve F, (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W ↦ by
      rw [map_map]
      congr 1
      ext a
      simp [h_loc_21455]
    have h_loc_20096 : ∀ z, Ψ (weierstrass_uniformization_point _ L₁ z) = weierstrass_uniformization_point _ L₂ (τ (σ α) * z) := by
      rw [h_loc_21455]
      exact hΨ
    have key := period_lattice_map_conjugation hF τ (tau_le W₁) (tau_le W₂) hL₁ hL₂ hmul hΨ h_loc_20096
    have hg : ∀ x, τ (ι x) = ι (g x) := fun x ↦ hτ x
    apply h_inj_7
    rw [hφ, weierstrass_base_change_automorphism W₁ σ ι h₁ τ (tau_le W₁) g hg, ← key, ← hφ,
      weierstrass_base_change_automorphism W₂ σ ι h₂ τ (tau_le W₂) g hg]
  ·
    intro P hP
    obtain ⟨z, hz⟩ := uniformization_surjective hF hL₁ (map_affine_points_1 ι h₁ P)
    have h_loc_20203 : z ∉ L'.lattice := fun h ↦ hP ((exists_det_difference_representation P z hz.symm).2 h)
    have hz₁ : z ∉ L₁.lattice := fun h ↦ h_loc_20203 (hle h)
    have hxP := affine_point_period_comparison ι h₁ hF hL₁ hz₁ hz.symm
    have h_loc_6446 : ∀ t ∈ s, ι (point_x_coord (T t)) = weierstrass_uniformization_coordinate (W₁.map σ) L₁ t := fun t ht ↦
      affine_point_period_comparison ι h₁ hF hL₁ (hs.2.1 t ht).2 (hT t ht)
    have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
      h_loc_20203 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
    have h_mem_625 : ∀ t ∈ s, ι (point_x_coord (P - T t)) = weierstrass_uniformization_coordinate (W₁.map σ) L₁ (z - t) := by
      intro t ht
      refine affine_point_period_comparison ι h₁ hF hL₁ (hzt t ht) ?_
      rw [map_sub, hT t ht, ← hz, sub_eq_iff_eq_add, ← weierstrass_map_add hF hL₁, sub_add_cancel]
    refine ⟨fun Q hQ hx ↦ ?_, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hQ
      have e : L₁.weierstrassP z = L₁.weierstrassP t := by
        have e' := congrArg ι hx
        rw [hxP, h_loc_6446 t ht, weierstrass_uniformization_coordinate, weierstrass_uniformization_coordinate] at e'
        exact sub_left_injective e'
      rcases (hF L₁).2 z hz₁ t (hs.2.1 t ht).2 e with h | h
      · exact h_loc_20203 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
      · exact h_loc_20203 (by simpa using sub_mem (hle h) (hs.2.1 t ht).1)
    · apply ι.injective
      have h_loc_10657 : σ α * z ∉ L₂.lattice := fun h ↦ h_loc_20203 ((hL' z).2 h)
      have hx₂ : ι (point_x_coord (φ P)) = weierstrass_uniformization_coordinate (W₂.map σ) L₂ (σ α * z) :=
        affine_point_period_comparison ι h₂ hF hL₂ h_loc_10657 (by rw [hφ, ← hz, hΨ])
      have hsym : ∑ Q ∈ s.image T, point_x_coord (P + Q) = ∑ Q ∈ s.image T, point_x_coord (P - Q) :=
        Finset.sum_nbij' (fun Q ↦ -Q) (fun Q ↦ -Q) h_lt_676 h_lt_676 (fun Q _ ↦ neg_neg Q)
          (fun Q _ ↦ neg_neg Q) (fun Q _ ↦ by rw [sub_neg_eq_add])
      have hsum : ∑ t ∈ s, (ι (point_x_coord (P - T t)) - ι (point_x_coord (T t))) =
          ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t) :=
        Finset.sum_congr rfl fun t ht ↦ by rw [h_mem_625 t ht, h_loc_6446 t ht, weierstrass_uniformization_coordinate, weierstrass_uniformization_coordinate]; ring
      rw [Finset.sum_sub_distrib, hsym, ← Finset.sum_sub_distrib, Finset.sum_image h_inj_39, hx₂]
      simp only [map_sub, map_mul, map_pow, map_inv₀, map_add, map_div₀, map_sum, map_ofNat, h_le_3730,
        hxP, hsum]
      obtain ⟨component_mul_projection_apply, -⟩ := weierstrass_p_scaled_lattice_sum h_ne_zero_1056 hL' hs z
      rw [weierstrass_uniformization_coordinate, weierstrass_uniformization_coordinate, component_mul_projection_apply, map_b₂, map_b₂]
      ring

end Corollaries_1
