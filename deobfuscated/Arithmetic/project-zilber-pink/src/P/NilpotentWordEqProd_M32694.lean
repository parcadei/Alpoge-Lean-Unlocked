import Mathlib
import P.WeightedIrreducibilityBounds_M35656
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1
open LieAlgebra LieSubalgebra

theorem semisimple_eq_zero_of_pow {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    (hf : f.IsSemisimple) (n : ℕ) (y : V) (hy : (f ^ n) y = 0) : f y = 0 := by
  have hp' : ∀ v ∈ LinearMap.ker (f ^ n), f v ∈ LinearMap.ker (f ^ n) := by
    intro v wed_100
    simp only [LinearMap.mem_ker] at wed_100 ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, wed_100, map_zero]
  have hp : LinearMap.ker (f ^ n) ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule]; exact fun v wed_100 => hp' v wed_100
  have key : ∀ (m : ℕ) (v : LinearMap.ker (f ^ n)), (((f.restrict hp') ^ m) v : V) = (f ^ m) v := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, LinearMap.restrict_coe_apply, ih, ← Module.End.mul_apply,
        ← pow_succ']
  have h0 : f.restrict hp' = 0 := by
    apply Module.End.eq_zero_of_isNilpotent_isSemisimple _ (hf.restrict hp)
    refine ⟨n, ?_⟩
    ext v
    rw [key]
    simp
  have := congrArg (fun g : Module.End ℂ (LinearMap.ker (f ^ n)) => ((g ⟨y, hy⟩ : LinearMap.ker (f ^ n)) : V)) h0
  simpa [LinearMap.restrict_coe_apply] using this

theorem exists_cartan_of_ad_semisimple {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    (x : 𝔤) (hx : (LieAlgebra.ad ℂ 𝔤 x).IsSemisimple) :
    ∃ K : LieSubalgebra ℂ 𝔤, K.IsCartanSubalgebra ∧ x ∈ K := by
  have hC : ∀ y ∈ engel ℂ x, ⁅x, y⁆ = 0 := fun y hy => by
    obtain ⟨n, hn⟩ := (mem_engel_iff ℂ x y).mp hy
    simpa using semisimple_eq_zero_of_pow _ hx n y hn
  obtain ⟨c, hc⟩ := LieAlgebra.exists_isCartanSubalgebra_engel ℂ (engel ℂ x)
  have hxK : x ∈ (engel ℂ c).map (engel ℂ x).incl := by
    rw [mem_map]
    refine ⟨⟨x, self_mem_engel ℂ x⟩, (mem_engel_iff ℂ c _).mpr ⟨1, ?_⟩, rfl⟩
    apply Subtype.ext
    have h1 : ⁅x, (c : 𝔤)⁆ = 0 := hC c c.2
    simp only [pow_one, LieAlgebra.ad_apply, LieSubalgebra.coe_bracket, ZeroMemClass.coe_zero]
    rw [← lie_skew, h1, neg_zero]
  refine ⟨(engel ℂ c).map (engel ℂ x).incl, ⟨?_, ?_⟩, hxK⟩
  · have e := LieSubalgebra.equivMapOfInjective (engel ℂ x).incl (engel ℂ c)
      (fun a b h => Subtype.ext h)
    exact e.nilpotent_iff_equiv_nilpotent.mp hc.nilpotent
  · apply le_antisymm _ (LieSubalgebra.le_normalizer _)
    intro n hn
    rw [mem_normalizer_iff] at hn
    have h1 := hn x hxK
    rw [mem_map] at h1
    obtain ⟨z, -, hz⟩ := h1
    have twice_const_le : n ∈ engel ℂ x := by
      rw [mem_engel_iff]
      refine ⟨2, ?_⟩
      have h2 : ⁅x, ⁅n, x⁆⁆ = 0 := by rw [← hz]; exact hC z z.2
      rw [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, ← lie_skew x n, lie_neg, h2, neg_zero]
    have hnN : (⟨n, twice_const_le⟩ : engel ℂ x) ∈ (engel ℂ c).normalizer := by
      rw [mem_normalizer_iff]
      intro y hy
      have h3 := hn y (by rw [mem_map]; exact ⟨y, hy, rfl⟩)
      rw [mem_map] at h3
      obtain ⟨w, hw, hw'⟩ := h3
      have : w = ⁅(⟨n, twice_const_le⟩ : engel ℂ x), y⁆ := Subtype.ext hw'
      rw [← this]; exact hw
    rw [hc.self_normalizing] at hnN
    rw [mem_map]
    exact ⟨_, hnN, rfl⟩


section Aut
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def lie_element_endomorphism (e : 𝔤) : Module.End ℂ 𝔤 :=
  ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤), (j.factorial : ℂ)⁻¹ • LieAlgebra.ad ℂ 𝔤 e ^ j

theorem nilpotent_pow_finrank_eq_zero (f : Module.End ℂ 𝔤) (hf : IsNilpotent f) :
    f ^ Module.finrank ℂ 𝔤 = 0 := by
  obtain ⟨m, hm⟩ := hf
  have h := Module.End.ker_pow_le_ker_pow_finrank f m
  rw [hm, LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top] at h
  exact h

local instance h_arg_10593 : Module ℚ 𝔤 := Module.compHom 𝔤 (algebraMap ℚ ℂ)

def nilpotent_ad_exp_equiv (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤 :=
  LieDerivation.exp (LieDerivation.ad ℂ 𝔤 e)
    (by rw [LieDerivation.coe_ad_apply_eq_ad_apply]; exact he)

theorem exp_ad_apply (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    nilpotent_ad_exp_equiv e he y = lie_element_endomorphism e y := by
  unfold nilpotent_ad_exp_equiv
  rw [LieDerivation.exp_map_apply, LieDerivation.coe_ad_apply_eq_ad_apply,
    IsNilpotent.exp_eq_sum (nilpotent_pow_finrank_eq_zero _ he), lie_element_endomorphism, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  show (algebraMap ℚ ℂ ((j.factorial : ℚ)⁻¹)) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y) =
    ((j.factorial : ℂ)⁻¹) • ((LieAlgebra.ad ℂ 𝔤 e ^ j) y)
  simp

def nilpotent_word_equiv : (w : List 𝔤) → (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) → 𝔤 ≃ₗ⁅ℂ⁆ 𝔤
  | [], _ => LieEquiv.refl
  | e :: w, h => (nilpotent_word_equiv w fun a ha => h a (List.mem_cons_of_mem e ha)).trans
      (nilpotent_ad_exp_equiv e (h e List.mem_cons_self))

theorem nilpotent_word_eq_prod (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (y : 𝔤) :
    nilpotent_word_equiv w h y = (w.map lie_element_endomorphism).prod y := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    simp only [nilpotent_word_equiv, LieEquiv.trans_apply, List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [exp_ad_apply, ih]

omit [FiniteDimensional ℂ 𝔤] in
theorem map_mem_engel (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (y z : 𝔤) (hz : z ∈ LieSubalgebra.engel ℂ y) :
    σ z ∈ LieSubalgebra.engel ℂ (σ y) := by
  rw [LieSubalgebra.mem_engel_iff] at hz ⊢
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, ?_⟩
  have key : ∀ m (v : 𝔤), (LieAlgebra.ad ℂ 𝔤 (σ y) ^ m) (σ v) = σ ((LieAlgebra.ad ℂ 𝔤 y ^ m) v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, LieEquiv.map_lie]
  rw [key, hn, map_zero]

theorem exp_ad_symm (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (eva_108 : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e))) (x : 𝔤) :
    (nilpotent_ad_exp_equiv e he).symm x = nilpotent_ad_exp_equiv (-e) eva_108 x := by
  show IsNilpotent.exp (-(LieDerivation.ad ℂ 𝔤 e).toLinearMap) x =
    IsNilpotent.exp (LieDerivation.ad ℂ 𝔤 (-e)).toLinearMap x
  rw [map_neg]; rfl

end Aut

def ad_nilpotent_word_into_cartan : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (y : 𝔤),
  (LieSubalgebra.engel ℂ y).IsCartanSubalgebra →
  ∃ w : List 𝔤, (∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) ∧ (w.map lie_element_endomorphism).prod y ∈ H

def polynomial_continuity_condition_2 : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
  [LieAlgebra.IsKilling ℂ 𝔤] (K : LieSubalgebra ℂ 𝔤) [K.IsCartanSubalgebra],
  ∃ y ∈ K, LieSubalgebra.engel ℂ y = K

theorem cartan_bracket_eq_zero {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] :
    ∀ a ∈ H, ∀ b ∈ H, ⁅a, b⁆ = 0 := fun a ha b hb =>
  congrArg Subtype.val (trivial_lie_zero H H ⟨a, ha⟩ ⟨b, hb⟩)

theorem arithmetic_valuation_of_ring_conditions (hc : ad_nilpotent_word_into_cartan) (hg : polynomial_continuity_condition_2) : polynomial_arithmetic_valuation_condition := by
  intro 𝔤 _ _ _ _ H _ x hx
  obtain ⟨K, hK, hxK⟩ := exists_cartan_of_ad_semisimple x hx
  haveI := hK
  obtain ⟨y, hlo_123, h_loc_17223⟩ := hg 𝔤 K
  obtain ⟨w, hw, hwy⟩ := hc 𝔤 H y (h_loc_17223 ▸ hK)
  set σ := nilpotent_word_equiv w hw
  have h_loc_4598 : σ y ∈ H := by rw [nilpotent_word_eq_prod]; exact hwy
  have hHK : ∀ h ∈ H, σ.symm h ∈ K := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ y) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_bracket_eq_zero H _ h_loc_4598 _ hh⟩
    have h2 := map_mem_engel σ.symm (σ y) h h1
    rw [LieEquiv.symm_apply_apply, h_loc_17223] at h2
    exact h2
  have h_subset_84 : ∀ k ∈ K, σ k ∈ H := by
    intro k hk
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅k, σ.symm h⁆ = 0 := cartan_bracket_eq_zero K _ hk _ (hHK h hh)
    have h4 : ⁅σ k, h⁆ = σ ⁅k, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]
    exact H.zero_mem
  refine ⟨w, hw, ?_⟩
  change (w.map lie_element_endomorphism).prod x ∈ H
  rw [← nilpotent_word_eq_prod w hw]
  exact h_subset_84 x hxK

theorem ring_algebra_compatibility : polynomial_continuity_condition_2 := by
  intro 𝔤 _ _ _ _ K _
  classical
  have hex : ∃ frame_residual : K, ∀ χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero}, (χ.1 : K → ℂ) frame_residual ≠ 0 := by
    obtain ⟨frame_residual, hy0⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun χ : {χ : LieModule.Weight ℂ K 𝔤 // χ.IsNonZero} => (χ.1.toLinear : Module.Dual ℂ K))
      (fun χ => by
        by_contra hc
        push Not at hc
        exact χ.2 (by ext x; exact hc x))
    exact ⟨frame_residual, fun χ => hy0 χ⟩
  obtain ⟨frame_residual, hy0⟩ := hex
  refine ⟨(frame_residual : 𝔤), frame_residual.2, ?_⟩
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := (LieSubalgebra.mem_engel_iff ℂ (frame_residual : 𝔤) z).mp hz
    have hT : LieModule.toEnd ℂ K 𝔤 frame_residual = LieAlgebra.ad ℂ 𝔤 (frame_residual : 𝔤) := by
      ext v; simp
    have h_loc_8439 : z ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) frame_residual := by
      rw [LieModule.mem_genWeightSpaceOf]
      exact ⟨n, by simpa [hT] using hn⟩
    have htop : z ∈ ⨆ χ : K → ℂ, LieModule.genWeightSpace 𝔤 χ := by
      rw [LieModule.iSup_genWeightSpace_eq_top]; exact LieSubmodule.mem_top z
    rw [iSup_split_single _ (0 : K → ℂ)] at htop
    have hB : (⨆ (χ : K → ℂ) (_ : χ ≠ 0), LieModule.genWeightSpace 𝔤 χ) ≤
        ⨆ (μ : ℂ) (_ : μ ≠ 0), LieModule.genWeightSpaceOf 𝔤 μ frame_residual := by
      refine iSup₂_le fun χ hχ => ?_
      by_cases hb : LieModule.genWeightSpace 𝔤 χ = ⊥
      · rw [hb]; exact bot_le
      · have eva_108 : χ frame_residual ≠ 0 := hy0 ⟨⟨χ, hb⟩, fun h => hχ h⟩
        exact (LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 frame_residual χ).trans
          (le_iSup₂_of_le (χ frame_residual) eva_108 le_rfl)
    obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup _ _ z).mp htop
    have ha0 : a ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) frame_residual := by
      have := LieModule.genWeightSpace_le_genWeightSpaceOf 𝔤 frame_residual (0 : K → ℂ) ha
      simpa using this
    have analytic_polynomial_condition_of_special_linear : b ∈ LieModule.genWeightSpaceOf 𝔤 (0 : ℂ) frame_residual := by
      have : b = z - a := by rw [← hab]; abel
      rw [this]; exact sub_mem h_loc_8439 ha0
    have hdis := (LieModule.iSupIndep_genWeightSpaceOf ℂ K 𝔤 frame_residual) (0 : ℂ)
    have hb' : b = 0 := by
      have := hdis.le_bot ((LieSubmodule.mem_inf _ _ b).mpr ⟨analytic_polynomial_condition_of_special_linear, hB hb⟩)
      simpa using this
    have hza : z = a := by rw [← hab, hb', add_zero]
    rw [hza]
    have h0 := LieAlgebra.rootSpace_zero_eq ℂ 𝔤 K
    have : a ∈ LieAlgebra.rootSpace K (0 : K → ℂ) := ha
    rw [h0] at this
    exact this
  · intro h hh
    rw [LieSubalgebra.mem_engel_iff]
    exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_bracket_eq_zero K _ frame_residual.2 _ hh⟩

theorem arithmetic_valuation_of_algebra_condition (hc : ad_nilpotent_word_into_cartan) : polynomial_arithmetic_valuation_condition := arithmetic_valuation_of_ring_conditions hc ring_algebra_compatibility

section Analytic
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

def lie_coordinates : 𝔤 ≃ₗ[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) := (Module.finBasis ℂ 𝔤).equivFun

def continuous_coordinate_operator (A : Module.End ℂ 𝔤) :
    (Fin (Module.finrank ℂ 𝔤) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
  LinearMap.toContinuousLinearMap
    ((lie_coordinates.toLinearMap ∘ₗ A) ∘ₗ (lie_coordinates (𝔤 := 𝔤)).symm.toLinearMap)

theorem lie_coordinate_conjugation_apply (A : Module.End ℂ 𝔤) (v : Fin (Module.finrank ℂ 𝔤) → ℂ) :
    continuous_coordinate_operator A v = lie_coordinates (A (lie_coordinates.symm v)) := rfl

theorem coordinate_end_mul (A B : Module.End ℂ 𝔤) : continuous_coordinate_operator (A * B) = continuous_coordinate_operator A * continuous_coordinate_operator B := by
  ext1 v; simp [lie_coordinate_conjugation_apply]

theorem continuous_transform_one : continuous_coordinate_operator (1 : Module.End ℂ 𝔤) = 1 := by
  ext1 v; simp [lie_coordinate_conjugation_apply]

theorem coordinate_end_list_prod (l : List (Module.End ℂ 𝔤)) : continuous_coordinate_operator l.prod = (l.map continuous_coordinate_operator).prod := by
  induction l with
  | nil => simp [continuous_transform_one]
  | cons a l ih => simp [coordinate_end_mul, ih]

theorem coordinate_end_sum_smul (s : Finset ℕ) (c : ℕ → ℂ) (A : ℕ → Module.End ℂ 𝔤) :
    continuous_coordinate_operator (∑ j ∈ s, c j • A j) = ∑ j ∈ s, c j • continuous_coordinate_operator (A j) := by
  ext1 v; simp [lie_coordinate_conjugation_apply, map_sum, map_smul]

end Analytic

theorem has_deriv_at_exp_sum_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (N : ℕ) (hN : 2 ≤ N)
    (A : ℕ → W) :
    HasStrictDerivAt (fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
      (A 1) 0 := by
  have h := HasStrictDerivAt.sum (u := Finset.range N) (x := (0 : ℂ))
    (A := fun j c => (c ^ j * (j.factorial : ℂ)⁻¹) • A j)
    (fun j _ => ((hasStrictDerivAt_pow j (0 : ℂ)).mul_const ((j.factorial : ℂ)⁻¹)).smul_const (A j))
  have hf : (∑ i ∈ Finset.range N, fun c : ℂ => (c ^ i * (i.factorial : ℂ)⁻¹) • A i) =
      fun c : ℂ => ∑ j ∈ Finset.range N, (c ^ j * (j.factorial : ℂ)⁻¹) • A j := by
    funext c; simp [Finset.sum_apply]
  rw [hf] at h
  refine h.congr_deriv ?_
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    rcases j with _ | _ | j
    · simp
    · exact absurd rfl hj
    · simp
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

theorem has_strict_fderiv_at_prod_one {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {𝔸 : Type*} [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸] {ι : Type*} (l : List ι) (f : ι → P → 𝔸) (f' : ι → P →L[ℂ] 𝔸) (x : P)
    (h1 : ∀ i, f i x = 1) (hd : ∀ i, HasStrictFDerivAt (f i) (f' i) x) :
    HasStrictFDerivAt (fun p => (l.map fun i => f i p).prod) (l.map f').sum x := by
  induction l with
  | nil => simpa using hasStrictFDerivAt_const (1 : 𝔸) x
  | cons i l ih =>
    have hg : (l.map fun i => f i x).prod = 1 := by
      rw [List.prod_eq_one]; intro a ha; obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha; exact h1 j
    have h := (hd i).mul' ih
    rw [h1 i, hg, one_smul] at h
    have hf : (fun p => ((i :: l).map fun i => f i p).prod) =
        (f i * fun p => (l.map fun i => f i p).prod) := by
      funext p; simp
    rw [hf]
    refine h.congr_fderiv ?_
    rw [List.map_cons, List.sum_cons, add_comm]
    congr 1
    ext1 v; simp

section h_arg_1417
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem exp_ad_smul_eq_sum (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    lie_element_endomorphism (c • e) = ∑ j ∈ Finset.range (Module.finrank ℂ 𝔤 + 1 + 1),
      (c ^ j * (j.factorial : ℂ)⁻¹) • LieAlgebra.ad ℂ 𝔤 e ^ j := by
  unfold lie_element_endomorphism
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 := nilpotent_pow_finrank_eq_zero _ he
  have h1 : LieAlgebra.ad ℂ 𝔤 e ^ (Module.finrank ℂ 𝔤 + 1) = 0 := by rw [pow_succ, h0, zero_mul]
  rw [h0, h1, smul_zero, smul_zero, add_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_pow, smul_smul, mul_comm]

omit [FiniteDimensional ℂ 𝔤] in
theorem is_nilpotent_ad_smul (e : 𝔤) (he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) (c : ℂ) :
    IsNilpotent (LieAlgebra.ad ℂ 𝔤 (c • e)) := by
  obtain ⟨k, hk⟩ := he
  exact ⟨k, by rw [map_smul, smul_pow, hk, smul_zero]⟩

theorem lie_coordinates_apply (A : Module.End ℂ 𝔤) (z : 𝔤) : lie_coordinates (A z) = continuous_coordinate_operator A (lie_coordinates z) := by
  rw [lie_coordinate_conjugation_apply, LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1000000 in
theorem lie_coordinates_orbit_image [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra]
    (h0 : 𝔤) (log_height_linear_family : h0 ∈ H) (hreg : LieSubalgebra.engel ℂ h0 = H) :
    lie_coordinates '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ H, v = (w.map lie_element_endomorphism).prod z} ∈ nhds (lie_coordinates h0) := by
  classical
  let ι := {χ : LieModule.Weight ℂ H 𝔤 // χ.IsNonZero}
  let _ : Fintype ι := Fintype.ofFinite ι
  have hex : ∀ i : ι, ∃ x ∈ LieAlgebra.rootSpace H (i.1 : H → ℂ), x ≠ 0 :=
    fun i => i.1.exists_ne_zero
  choose e h_loc_4937 h_loc_23496 using hex
  have hχ : ∀ i : ι, (i.1 : H → ℂ) ≠ 0 := fun i h => i.2 h
  have hnil : ∀ i, IsNilpotent (LieAlgebra.ad ℂ 𝔤 (e i)) := fun i =>
    LieAlgebra.isNilpotent_ad_of_mem_rootSpace (H := H) (hχ i) (h_loc_4937 i)
  have h_loc_19016 : ∀ i : ι, ⁅e i, h0⁆ = -((i.1 : H → ℂ) ⟨h0, log_height_linear_family⟩) • e i := fun i => by
    have h := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (h_loc_4937 i) ⟨h0, log_height_linear_family⟩
    change ⁅h0, e i⁆ = _ at h
    rw [← lie_skew, h, neg_smul]
  have com_102 : ∀ i : ι, (i.1 : H → ℂ) ⟨h0, log_height_linear_family⟩ ≠ 0 := by
    intro i hi
    have h1 : e i ∈ LieSubalgebra.engel ℂ h0 := by
      rw [LieSubalgebra.mem_engel_iff]
      refine ⟨1, ?_⟩
      rw [pow_one, LieAlgebra.ad_apply, ← lie_skew, h_loc_19016 i, hi, neg_zero, zero_smul, neg_zero]
    rw [hreg] at h1
    have h2 : e i ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by
      rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H]; exact h1
    have hd : Disjoint (LieModule.genWeightSpace 𝔤 (i.1 : H → ℂ))
        (LieModule.genWeightSpace 𝔤 (0 : H → ℂ)) :=
      (LieModule.iSupIndep_genWeightSpace ℂ H 𝔤).pairwiseDisjoint (hχ i)
    have := hd.le_bot ((LieSubmodule.mem_inf _ _ _).mpr ⟨h_loc_4937 i, h2⟩)
    exact h_loc_23496 i (by simpa using this)
  let n := Module.finrank ℂ 𝔤
  let l := (Finset.univ : Finset ι).toList
  let b := Module.finBasis ℂ H
  let m := Module.finrank ℂ H
  obtain ⟨h_arg_2480, h_loc_20176⟩ : ∃ h_arg_2480 : ι → ℂ → ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)), h_arg_2480 = fun i c =>
      ∑ j ∈ Finset.range (n + 1 + 1), (c ^ j * (j.factorial : ℂ)⁻¹) •
        continuous_coordinate_operator (LieAlgebra.ad ℂ 𝔤 (e i) ^ j) := ⟨_, rfl⟩
  have hfexp : ∀ i c, h_arg_2480 i c = continuous_coordinate_operator (lie_element_endomorphism (c • e i)) := fun i c => by
    rw [h_loc_20176, exp_ad_smul_eq_sum (e i) (hnil i) c, coordinate_end_sum_smul]
  have h_loc_9976 : ∀ i, h_arg_2480 i 0 = 1 := fun i => by
    rw [h_loc_20176]
    dsimp only
    rw [Finset.sum_eq_single 0]
    · simp [continuous_transform_one]
    · intro j _ hj; simp [zero_pow hj]
    · intro h; simp at h
  let ArithmeticCompatibility : (Fin m → ℂ) →L[ℂ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    (lie_coordinates.toLinearMap ∘ₗ H.toSubmodule.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  let F : (ι → ℂ) × (Fin m → ℂ) → (Fin n → ℂ) := fun p =>
    (l.map fun i => h_arg_2480 i (p.1 i)).prod (lie_coordinates (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
  have h_loc_2541 : ∀ p, F p ∈ lie_coordinates '' {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w,
      IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧ ∃ z ∈ H, v = (w.map lie_element_endomorphism).prod z} := by
    intro p
    refine ⟨((l.map fun i => p.1 i • e i).map lie_element_endomorphism).prod (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)),
      ⟨l.map fun i => p.1 i • e i, ?_, _, H.add_mem log_height_linear_family (b.equivFun.symm p.2).2, rfl⟩, ?_⟩
    · intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact is_nilpotent_ad_smul _ (hnil i) _
    · rw [lie_coordinates_apply, coordinate_end_list_prod, List.map_map, List.map_map]
      simp only [F, hfexp, Function.comp_def]
  obtain ⟨f', hf'⟩ : ∃ f' : ι → ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)),
      f' = fun i =>
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (continuous_coordinate_operator (LieAlgebra.ad ℂ 𝔤 (e i) ^ 1))).comp
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) :=
    ⟨_, rfl⟩
  have exists_normalized_moment_derivative : ∀ i, HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => h_arg_2480 i (p.1 i)) (f' i) 0 := by
    intro i
    have hg := has_deriv_at_exp_sum_zero (W := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (n + 1 + 1) (by omega)
      (fun j => continuous_coordinate_operator (LieAlgebra.ad ℂ 𝔤 (e i) ^ j))
    have hf : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => p.1 i)
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))) 0 :=
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt
    rw [h_loc_20176, hf']
    exact HasStrictFDerivAt.comp (0 : (ι → ℂ) × (Fin m → ℂ)) (hasStrictDerivAt_iff_hasStrictFDerivAt.mp hg) hf
  have height_bound_prod : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => h_arg_2480 i (p.1 i)).prod)
      (l.map f').sum 0 :=
    has_strict_fderiv_at_prod_one l (fun i p => h_arg_2480 i (p.1 i)) f' (0 : (ι → ℂ) × (Fin m → ℂ)) (fun i => h_loc_9976 i) exists_normalized_moment_derivative
  have hu : HasStrictFDerivAt (fun p : (ι → ℂ) × (Fin m → ℂ) =>
      lie_coordinates (h0 + ((b.equivFun.symm p.2 : H) : 𝔤)))
      (ArithmeticCompatibility.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) 0 := by
    have : (fun p : (ι → ℂ) × (Fin m → ℂ) => lie_coordinates (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))) =
        fun p => lie_coordinates h0 + (ArithmeticCompatibility.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) p := by
      funext p; rw [map_add]; rfl
    rw [this]
    exact ((ArithmeticCompatibility.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))).hasStrictFDerivAt).const_add _
  have hF := height_bound_prod.clm_apply hu
  have hc0 : ∀ i, h_arg_2480 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i) = 1 := fun i => h_loc_9976 i
  let G' : ((ι → ℂ) × (Fin m → ℂ)) →L[ℂ] (Fin n → ℂ) :=
    ArithmeticCompatibility.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ)) +
      (∑ k, (ContinuousLinearMap.proj k).smulRight (lie_coordinates ⁅e k, h0⁆)).comp
        (ContinuousLinearMap.fst ℂ (ι → ℂ) (Fin m → ℂ))
  have h_loc_13059 : ∀ t s, G' (t, s) = ArithmeticCompatibility s + ∑ k, t k • lie_coordinates ⁅e k, h0⁆ := fun t s => by
    simp [G']
  have heq : ((fun p : (ι → ℂ) × (Fin m → ℂ) => (l.map fun i => h_arg_2480 i (p.1 i)).prod) 0).comp
      (ArithmeticCompatibility.comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (Fin m → ℂ))) +
      ((l.map f').sum).flip (lie_coordinates (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤)))
      = G' := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨t, s⟩ := p
    rw [h_loc_13059]
    simp only [hc0, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, l, Finset.sum_map_toList, hf']
    simp
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lie_coordinate_conjugation_apply, LinearEquiv.symm_apply_apply, LieAlgebra.ad_apply]
  have dimension_eq_1 := hF.congr_fderiv heq
  have hH : ∀ z ∈ H, lie_coordinates z ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun z hz =>
    ⟨(0, b.equivFun ⟨z, hz⟩), by
      change G' (0, b.equivFun ⟨z, hz⟩) = lie_coordinates z
      rw [h_loc_13059]; simp [ArithmeticCompatibility]⟩
  have hE : ∀ i, lie_coordinates (e i) ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) := fun i => by
    refine ⟨(Pi.single i (-((i.1 : H → ℂ) ⟨h0, log_height_linear_family⟩))⁻¹, 0), ?_⟩
    change G' (Pi.single i (-((i.1 : H → ℂ) ⟨h0, log_height_linear_family⟩))⁻¹, 0) = lie_coordinates (e i)
    rw [h_loc_13059]
    simp only [map_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, h_loc_19016 i, map_smul, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (com_102 i)),
        one_smul]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hsurj : LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨g, rfl⟩ := lie_coordinates.surjective v
    let witt_coordinate_bound_2 : Submodule ℂ 𝔤 := (LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))).comap (lie_coordinates : 𝔤 ≃ₗ[ℂ] _).toLinearMap
    suffices g ∈ witt_coordinate_bound_2 from this
    have hle : ∀ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤) ≤ witt_coordinate_bound_2 := by
      intro χ x hx
      by_cases hz : χ.IsZero
      · have h_loc_23187 : (χ : H → ℂ) = 0 := hz
        have hx' : x ∈ LieAlgebra.rootSpace H (0 : H → ℂ) := by rw [← h_loc_23187]; exact hx
        rw [LieAlgebra.rootSpace_zero_eq ℂ 𝔤 H] at hx'
        exact hH x hx'
      · let i : ι := ⟨χ, hz⟩
        have hfr := LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ hz
        obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e i, h_loc_4937 i⟩ : LieAlgebra.rootSpace H χ)
          (fun h => h_loc_23496 i (congrArg Subtype.val h))).mp hfr ⟨x, hx⟩
        have hxc : x = c • e i := (congrArg Subtype.val hc).symm
        show lie_coordinates x ∈ LinearMap.range (G' : ((ι → ℂ) × (Fin m → ℂ)) →ₗ[ℂ] (Fin n → ℂ))
        rw [hxc, map_smul]
        exact Submodule.smul_mem _ c (hE i)
    have htop : (⨆ χ : LieModule.Weight ℂ H 𝔤, (LieModule.genWeightSpace 𝔤 χ : Submodule ℂ 𝔤)) = ⊤ :=
      LieSubmodule.iSup_toSubmodule_eq_top.mpr (LieModule.iSup_genWeightSpace_eq_top' ℂ H 𝔤)
    have : (⊤ : Submodule ℂ 𝔤) ≤ witt_coordinate_bound_2 := htop ▸ iSup_le hle
    exact this Submodule.mem_top
  have is_unit_of_matrix_base_change := dimension_eq_1.map_nhds_eq_of_surj hsurj
  have hmem := Filter.image_mem_map (m := fun p : (ι → ℂ) × (Fin m → ℂ) =>
    (l.map fun i => h_arg_2480 i (p.1 i)).prod (lie_coordinates (h0 + ((b.equivFun.symm p.2 : H) : 𝔤))))
    (Filter.univ_mem (f := nhds (0 : (ι → ℂ) × (Fin m → ℂ))))
  rw [is_unit_of_matrix_base_change] at hmem
  have h_mem_2130 : (l.map fun i => h_arg_2480 i ((0 : (ι → ℂ) × (Fin m → ℂ)).1 i)).prod
      (lie_coordinates (h0 + ((b.equivFun.symm (0 : (ι → ℂ) × (Fin m → ℂ)).2 : H) : 𝔤))) = lie_coordinates h0 := by
    simp [h_loc_9976]
  rw [h_mem_2130] at hmem
  refine Filter.mem_of_superset hmem ?_
  rintro _ ⟨p, -, rfl⟩
  exact h_loc_2541 p
end h_arg_1417

section Core
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem exp_ad_list_append (w₁ w₂ : List 𝔤) (h : ∀ e ∈ w₁ ++ w₂, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e))
    (x : 𝔤) : nilpotent_word_equiv (w₁ ++ w₂) h x = nilpotent_word_equiv w₁ (fun e he => h e (List.mem_append_left _ he))
      (nilpotent_word_equiv w₂ (fun e he => h e (List.mem_append_right _ he)) x) := by
  rw [nilpotent_word_eq_prod, nilpotent_word_eq_prod, nilpotent_word_eq_prod, List.map_append, List.prod_append,
    Module.End.mul_apply]

def lie_automorphism_condition (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) : Prop :=
  ∃ (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)), ∀ x, σ x = nilpotent_word_equiv w h x

theorem exp_ad_list_congr {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : lie_automorphism_condition σ) (h : ∀ x, τ x = σ x) : lie_automorphism_condition τ := by
  obtain ⟨w, hw, e⟩ := hσ
  exact ⟨w, hw, fun x => (h x).trans (e x)⟩

theorem compatible_equiv_trans {σ τ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : lie_automorphism_condition σ) (hτ : lie_automorphism_condition τ) : lie_automorphism_condition (σ.trans τ) := by
  obtain ⟨w₁, h₁, e₁⟩ := hσ
  obtain ⟨w₂, h₂, e₂⟩ := hτ
  refine ⟨w₂ ++ w₁, fun e he => (List.mem_append.mp he).elim (h₂ e) (h₁ e), fun x => ?_⟩
  rw [exp_ad_list_append, LieEquiv.trans_apply, e₁, e₂]

theorem inverse_nilpotent_product_preserves_structure (w : List 𝔤) (h : ∀ e ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 e)) :
    lie_automorphism_condition (nilpotent_word_equiv w h).symm := by
  induction w with
  | nil => exact ⟨[], fun e he => by simp at he, fun x => rfl⟩
  | cons e w ih =>
    have he : IsNilpotent (LieAlgebra.ad ℂ 𝔤 e) := h e List.mem_cons_self
    have eva_108 : IsNilpotent (LieAlgebra.ad ℂ 𝔤 (-e)) := by
      obtain ⟨k, hk⟩ := he; exact ⟨k, by rw [map_neg, neg_pow, hk, mul_zero]⟩
    have h1 : lie_automorphism_condition (nilpotent_ad_exp_equiv e he).symm :=
      ⟨[-e], fun a ha => by rw [List.mem_singleton.mp ha]; exact eva_108, fun x => by
        rw [exp_ad_symm e he eva_108]; rfl⟩
    exact exp_ad_list_congr (compatible_equiv_trans h1 (ih _)) fun x => rfl

theorem automorphism_condition_symm {σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤} (hσ : lie_automorphism_condition σ) : lie_automorphism_condition σ.symm := by
  obtain ⟨w, h, e⟩ := hσ
  have : σ = nilpotent_word_equiv w h := LieEquiv.ext e
  subst this
  exact inverse_nilpotent_product_preserves_structure w h

def lie_subalgebra_locus (L : LieSubalgebra ℂ 𝔤) : Set 𝔤 := {v | ∃ σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤, lie_automorphism_condition σ ∧ σ v ∈ L}

theorem mem_engel_iff_map_mem [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra]
    (σ : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) (v : 𝔤) (wed_100 : σ v ∈ L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra)
    (x : 𝔤) : x ∈ LieSubalgebra.engel ℂ v ↔ σ x ∈ L := by
  have h_loc_16413 : ∀ h ∈ L, σ.symm h ∈ LieSubalgebra.engel ℂ v := by
    intro h hh
    have h1 : h ∈ LieSubalgebra.engel ℂ (σ v) := by
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_bracket_eq_zero L _ wed_100 _ hh⟩
    have h2 := map_mem_engel σ.symm (σ v) h h1
    rwa [LieEquiv.symm_apply_apply] at h2
  constructor
  · intro hx
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := L), LieSubalgebra.mem_normalizer_iff]
    intro h hh
    have h3 : ⁅x, σ.symm h⁆ = 0 := by
      haveI := hc
      exact cartan_bracket_eq_zero (LieSubalgebra.engel ℂ v) _ hx _ (h_loc_16413 h hh)
    have h4 : ⁅σ x, h⁆ = σ ⁅x, σ.symm h⁆ := by rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]
    rw [h4, h3, map_zero]; exact L.zero_mem
  · intro hx
    have := h_loc_16413 _ hx
    rwa [LieEquiv.symm_apply_apply] at this

theorem engel_is_cartan_of_regular (x : 𝔤) (hx : LieAlgebra.IsRegular ℂ x) :
    (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := by
  have h : (Module.finrank ℂ 𝔤 : Cardinal) ≤ Cardinal.mk ℂ :=
    Cardinal.natCast_le_aleph0.trans (Cardinal.infinite_iff.mp inferInstance)
  refine ⟨?_, LieSubalgebra.normalizer_engel _ _⟩
  apply LieSubalgebra.isNilpotent_of_forall_le_engel
  intro y hy
  set determinant_product_equations : {LieSubalgebra.engel ℂ z | z ∈ LieSubalgebra.engel ℂ x} :=
    ⟨LieSubalgebra.engel ℂ x, x, LieSubalgebra.self_mem_engel _ _, rfl⟩
  suffices IsBot determinant_product_equations from @this ⟨LieSubalgebra.engel ℂ y, y, hy, rfl⟩
  apply LieAlgebra.engel_isBot_of_isMin h (LieSubalgebra.engel ℂ x) determinant_product_equations le_rfl
  rintro ⟨_, y, hy, rfl⟩ hyx
  suffices Module.finrank ℂ (LieSubalgebra.engel ℂ x) ≤ Module.finrank ℂ (LieSubalgebra.engel ℂ y) by
    suffices LieSubalgebra.engel ℂ y = LieSubalgebra.engel ℂ x from this.ge
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hyx this
  rw [(LieAlgebra.isRegular_iff_finrank_engel_eq_rank ℂ x).mp hx]
  apply LieAlgebra.rank_le_finrank_engel

theorem lie_coordinates_image_mem_nhds [LieAlgebra.IsKilling ℂ 𝔤] (L : LieSubalgebra ℂ 𝔤) [L.IsCartanSubalgebra] (v : 𝔤)
    (wed_100 : v ∈ lie_subalgebra_locus L) (hc : (LieSubalgebra.engel ℂ v).IsCartanSubalgebra) :
    lie_coordinates '' lie_subalgebra_locus L ∈ nhds (lie_coordinates v) := by
  obtain ⟨σ, hσ, h_loc_8803⟩ := wed_100
  have hz : LieSubalgebra.engel ℂ (σ v) = L := by
    ext x
    constructor
    · intro hx
      have h1 := map_mem_engel σ.symm (σ v) x hx
      rw [LieEquiv.symm_apply_apply] at h1
      have := (mem_engel_iff_map_mem L σ v h_loc_8803 hc _).mp h1
      rwa [LieEquiv.apply_symm_apply] at this
    · intro hx
      rw [LieSubalgebra.mem_engel_iff]
      exact ⟨1, by rw [pow_one, LieAlgebra.ad_apply]; exact cartan_bracket_eq_zero L _ h_loc_8803 _ hx⟩
  have h0 := lie_coordinates_orbit_image L (σ v) h_loc_8803 hz
  have hsub : {v : 𝔤 | ∃ w : List 𝔤, (∀ a ∈ w, IsNilpotent (LieAlgebra.ad ℂ 𝔤 a)) ∧
      ∃ z ∈ L, v = (w.map lie_element_endomorphism).prod z} ⊆ lie_subalgebra_locus L := by
    rintro _ ⟨w, hw, z, h_mem_2075, rfl⟩
    refine ⟨(nilpotent_word_equiv w hw).symm, inverse_nilpotent_product_preserves_structure w hw, ?_⟩
    rw [← nilpotent_word_eq_prod w hw, LieEquiv.symm_apply_apply]; exact h_mem_2075
  have h1 : lie_coordinates '' lie_subalgebra_locus L ∈ nhds (lie_coordinates (σ v)) :=
    Filter.mem_of_superset h0 (Set.image_mono hsub)
  let T : (Fin (Module.finrank ℂ 𝔤) → ℂ) ≃L[ℂ] (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    ((lie_coordinates.symm.trans σ.symm.toLinearEquiv).trans lie_coordinates).toContinuousLinearEquiv
  have hT : ∀ u, T (lie_coordinates u) = lie_coordinates (σ.symm u) := fun u => by
    simp [T]
  have h2 : T '' (lie_coordinates '' lie_subalgebra_locus L) ∈ nhds (T (lie_coordinates (σ v))) :=
    T.toHomeomorph.isOpenMap.image_mem_nhds h1
  rw [hT, LieEquiv.symm_apply_apply] at h2
  refine Filter.mem_of_superset h2 ?_
  rintro _ ⟨_, ⟨u, ⟨τ, hτ, h_loc_5363⟩, rfl⟩, rfl⟩
  refine ⟨σ.symm u, ⟨σ.trans τ, compatible_equiv_trans hσ hτ, ?_⟩, (hT u).symm⟩
  rw [LieEquiv.trans_apply, LieEquiv.apply_symm_apply]; exact h_loc_5363

end Core

section Line
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤]

theorem regular_iff_charpoly_coeff_ne_zero (x : 𝔤) : LieAlgebra.IsRegular ℂ x ↔
    (LieAlgebra.ad ℂ 𝔤 x).charpoly.coeff (LieAlgebra.rank ℂ 𝔤) ≠ 0 := by
  rw [LieAlgebra.isRegular_iff_natTrailingDegree_charpoly_eq_rank]
  have hle := LieAlgebra.rank_le_natTrailingDegree_charpoly_ad ℂ x
  constructor
  · intro h
    rw [← h]
    exact mt Polynomial.trailingCoeff_eq_zero.mp (LinearMap.charpoly_monic _).ne_zero
  · intro h
    exact le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero h) hle

theorem exists_polynomial_ad_charpoly_coeff (a d : 𝔤) (k : ℕ) : ∃ q : Polynomial ℂ, ∀ τ : ℂ,
    q.eval τ = (LieAlgebra.ad ℂ 𝔤 (τ • d + a)).charpoly.coeff k := by
  classical
  let b := Module.finBasis ℂ 𝔤
  let A := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 a)
  let D := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 d)
  let MX : Matrix (Fin (Module.finrank ℂ 𝔤)) (Fin (Module.finrank ℂ 𝔤)) (Polynomial ℂ) :=
    A.map (Polynomial.C (R := ℂ)) + (Polynomial.X : Polynomial ℂ) • D.map (Polynomial.C (R := ℂ))
  refine ⟨MX.charpoly.coeff k, fun τ => ?_⟩
  have h1 : MX.map (Polynomial.evalRingHom τ) =
      LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) := by
    rw [map_add, map_smul, map_add (LinearMap.toMatrix b b), map_smul]
    ext i j
    simp [MX, A, D]
    ring
  rw [← LinearMap.charpoly_toMatrix (LieAlgebra.ad ℂ 𝔤 (τ • d + a)) b, ← h1, Matrix.charpoly_map,
    Polynomial.coeff_map]
  rfl

theorem exists_regular_point_on_affine_line (a b : 𝔤) (hb : LieAlgebra.IsRegular ℂ b)
    (N : Set (Fin (Module.finrank ℂ 𝔤) → ℂ)) (hN : N ∈ nhds (lie_coordinates a)) :
    ∃ τ : ℂ, LieAlgebra.IsRegular ℂ (τ • (b - a) + a) ∧ lie_coordinates (τ • (b - a) + a) ∈ N := by
  obtain ⟨q, h_loc_5649⟩ := exists_polynomial_ad_charpoly_coeff a (b - a) (LieAlgebra.rank ℂ 𝔤)
  have tangent_size_one_of_height_axioms : q.eval 1 ≠ 0 := by
    rw [h_loc_5649, one_smul, sub_add_cancel]; exact (regular_iff_charpoly_coeff_ne_zero b).mp hb
  have hq : q ≠ 0 := by intro h; rw [h] at tangent_size_one_of_height_axioms; simp at tangent_size_one_of_height_axioms
  have hfin := Polynomial.finite_setOfPred_isRoot hq
  have hcont : Continuous fun τ : ℂ => lie_coordinates a + τ • (lie_coordinates b - lie_coordinates a) := by fun_prop
  have h1 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, lie_coordinates a + τ • (lie_coordinates b - lie_coordinates a) ∈ N := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply hcont.continuousAt.preimage_mem_nhds
    simpa using hN
  have h2 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ∉ {x | q.IsRoot x} \ {0} := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (hfin.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have h3 : ∀ᶠ τ in nhdsWithin (0 : ℂ) {0}ᶜ, τ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨τ, h_le_6668, h_loc_17938, h_le_4907⟩ := (h1.and (h2.and h3)).exists
  refine ⟨τ, ?_, ?_⟩
  · rw [regular_iff_charpoly_coeff_ne_zero, ← h_loc_5649]
    intro h; exact h_loc_17938 ⟨h, h_le_4907⟩
  · have : lie_coordinates (τ • (b - a) + a) = lie_coordinates a + τ • (lie_coordinates b - lie_coordinates a) := by
      rw [map_add, map_smul, map_sub, add_comm]
    rw [this]; exact h_le_6668

theorem regular_mem_cartan_locus [LieAlgebra.IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤) [H.IsCartanSubalgebra] (u : 𝔤)
    (hu : LieAlgebra.IsRegular ℂ u) : u ∈ lie_subalgebra_locus H := by
  have hrefl : lie_automorphism_condition (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  have hinj := (lie_coordinates (𝔤 := 𝔤)).injective
  have hA1 : ∀ v, v ∈ lie_subalgebra_locus H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (lie_coordinates v), ∀ v', lie_coordinates v' = p' → v' ∈ lie_subalgebra_locus H := by
    intro v wed_100 hr
    refine Filter.mem_of_superset (lie_coordinates_image_mem_nhds H v wed_100 (engel_is_cartan_of_regular v hr)) ?_
    rintro _ ⟨v'', hv'', rfl⟩ v' hv'
    rw [hinj hv']; exact hv''
  have hA2 : ∀ v, v ∉ lie_subalgebra_locus H → LieAlgebra.IsRegular ℂ v →
      ∀ᶠ p' in nhds (lie_coordinates v), ∀ v', lie_coordinates v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ lie_subalgebra_locus H := by
    intro v wed_100 hr
    haveI hL := engel_is_cartan_of_regular v hr
    refine Filter.mem_of_superset (lie_coordinates_image_mem_nhds (LieSubalgebra.engel ℂ v) v
      ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ v⟩ hL) ?_
    rintro _ ⟨v'', ⟨σ, hσ, h_loc_8803⟩, rfl⟩ v' hv' hr' ⟨ψ, hψ, h_loc_13641⟩
    have he : v' = v'' := hinj hv'
    subst he
    have hc' := engel_is_cartan_of_regular v' hr'
    have h1 : σ.symm v ∈ LieSubalgebra.engel ℂ v' :=
      (mem_engel_iff_map_mem (LieSubalgebra.engel ℂ v) σ v' h_loc_8803 hc' _).mpr
        (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ v)
    have h2 : ψ (σ.symm v) ∈ H := (mem_engel_iff_map_mem H ψ v' h_loc_13641 hc' _).mp h1
    exact wed_100 ⟨σ.symm.trans ψ, compatible_equiv_trans (automorphism_condition_symm hσ) hψ, h2⟩
  obtain ⟨h0, log_height_linear_family, hreg⟩ := ring_algebra_compatibility 𝔤 H
  have hc0 : (LieSubalgebra.engel ℂ h0).IsCartanSubalgebra := by rw [hreg]; infer_instance
  obtain ⟨h_lt_532, hr1, hm1⟩ := exists_regular_point_on_affine_line h0 u hu _ (lie_coordinates_image_mem_nhds H h0 ⟨LieEquiv.refl, hrefl, log_height_linear_family⟩ hc0)
  set h1 := h_lt_532 • (u - h0) + h0
  have h_le_3732 : h1 ∈ lie_subalgebra_locus H := by obtain ⟨v, wed_100, h_loc_1475⟩ := hm1; rw [← hinj h_loc_1475]; exact wed_100
  by_contra hnot
  obtain ⟨q, h_loc_5649⟩ := exists_polynomial_ad_charpoly_coeff h1 (u - h1) (LieAlgebra.rank ℂ 𝔤)
  have tangent_size_one_of_height_axioms : q.eval 1 ≠ 0 := by
    rw [h_loc_5649, one_smul, sub_add_cancel]; exact (regular_iff_charpoly_coeff_ne_zero u).mp hu
  have hq : q ≠ 0 := by intro h; rw [h] at tangent_size_one_of_height_axioms; simp at tangent_size_one_of_height_axioms
  have h_loc_6823 : ∀ τ, ¬ q.IsRoot τ → LieAlgebra.IsRegular ℂ (τ • (u - h1) + h1) := fun τ h => by
    rw [regular_iff_charpoly_coeff_ne_zero, ← h_loc_5649]; exact h
  have hℓ : ∀ τ : ℂ, lie_coordinates (τ • (u - h1) + h1) = lie_coordinates h1 + τ • (lie_coordinates u - lie_coordinates h1) :=
    fun τ => by rw [map_add, map_smul, map_sub, add_comm]
  have hcont : Continuous fun τ : ℂ => lie_coordinates (τ • (u - h1) + h1) := by
    simp_rw [hℓ]; fun_prop
  have hT : IsPreconnected ({τ | q.IsRoot τ}ᶜ : Set ℂ) :=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (Polynomial.finite_setOfPred_isRoot hq).countable
      ).isConnected.isPreconnected
  let A1 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', lie_coordinates v' = p' → v' ∈ lie_subalgebra_locus H}
  let A2 : Set (Fin (Module.finrank ℂ 𝔤) → ℂ) :=
    {p | ∀ᶠ p' in nhds p, ∀ v', lie_coordinates v' = p' → LieAlgebra.IsRegular ℂ v' → v' ∉ lie_subalgebra_locus H}
  have h_loc_15053 : IsOpen ((fun τ : ℂ => lie_coordinates (τ • (u - h1) + h1)) ⁻¹' A1) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have h_loc_2182 : IsOpen ((fun τ : ℂ => lie_coordinates (τ • (u - h1) + h1)) ⁻¹' A2) :=
    isOpen_setOf_eventually_nhds.preimage hcont
  have hcover : {τ | q.IsRoot τ}ᶜ ⊆ (fun τ : ℂ => lie_coordinates (τ • (u - h1) + h1)) ⁻¹' A1 ∪
      (fun τ : ℂ => lie_coordinates (τ • (u - h1) + h1)) ⁻¹' A2 := by
    intro τ hτ
    by_cases wed_100 : τ • (u - h1) + h1 ∈ lie_subalgebra_locus H
    · exact Or.inl (hA1 _ wed_100 (h_loc_6823 τ hτ))
    · exact Or.inr (hA2 _ wed_100 (h_loc_6823 τ hτ))
  have hne1 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => lie_coordinates (τ • (u - h1) + h1)) ⁻¹' A1).Nonempty := by
    have h_loc_10393 : ¬ q.IsRoot 0 := by
      intro h
      rw [Polynomial.IsRoot, h_loc_5649, zero_smul, zero_add] at h
      exact ((regular_iff_charpoly_coeff_ne_zero h1).mp hr1) h
    refine ⟨0, h_loc_10393, ?_⟩
    show (lie_coordinates ((0 : ℂ) • (u - h1) + h1)) ∈ A1
    rw [zero_smul, zero_add]
    exact hA1 _ h_le_3732 hr1
  have hne2 : ({τ | q.IsRoot τ}ᶜ ∩ (fun τ : ℂ => lie_coordinates (τ • (u - h1) + h1)) ⁻¹' A2).Nonempty := by
    refine ⟨1, fun h => tangent_size_one_of_height_axioms h, ?_⟩
    show (lie_coordinates ((1 : ℂ) • (u - h1) + h1)) ∈ A2
    rw [one_smul, sub_add_cancel]
    exact hA2 _ hnot hu
  obtain ⟨τ, hτ, hτ1, hτ2⟩ := hT _ _ h_loc_15053 h_loc_2182 hcover hne1 hne2
  have hr := h_loc_6823 τ hτ
  exact (hτ2.self_of_nhds _ rfl hr) (hτ1.self_of_nhds _ rfl)

end Line

theorem lie_algebra_ring_condition : ad_nilpotent_word_into_cartan := by
  intro 𝔤 _ _ _ _ H _ y hK
  have hrefl : lie_automorphism_condition (LieEquiv.refl : 𝔤 ≃ₗ⁅ℂ⁆ 𝔤) := ⟨[], fun e he => by simp at he, fun x => rfl⟩
  haveI := hK
  have hN := lie_coordinates_image_mem_nhds (LieSubalgebra.engel ℂ y) y ⟨LieEquiv.refl, hrefl, LieSubalgebra.self_mem_engel ℂ y⟩ hK
  obtain ⟨b, hb⟩ := LieAlgebra.exists_isRegular ℂ 𝔤
  obtain ⟨τ, hr, hm⟩ := exists_regular_point_on_affine_line y b hb _ hN
  obtain ⟨v, ⟨σ, hσ, h_loc_8803⟩, h_loc_1475⟩ := hm
  have wed_100 : v = τ • (b - y) + y := lie_coordinates.injective h_loc_1475
  subst wed_100
  obtain ⟨ψ, hψ, h_loc_13641⟩ := regular_mem_cartan_locus H _ hr
  have hc' := engel_is_cartan_of_regular _ hr
  have h1 : σ.symm y ∈ LieSubalgebra.engel ℂ (τ • (b - y) + y) :=
    (mem_engel_iff_map_mem (LieSubalgebra.engel ℂ y) σ _ h_loc_8803 hc' _).mpr
      (by rw [LieEquiv.apply_symm_apply]; exact LieSubalgebra.self_mem_engel ℂ y)
  have h2 : ψ (σ.symm y) ∈ H := (mem_engel_iff_map_mem H ψ _ h_loc_13641 hc' _).mp h1
  obtain ⟨w, hw, h_loc_23565⟩ := compatible_equiv_trans (automorphism_condition_symm hσ) hψ
  refine ⟨w, hw, ?_⟩
  rw [← nilpotent_word_eq_prod w hw, ← h_loc_23565]
  exact h2

theorem arithmetic_valuation_property_1 : polynomial_arithmetic_valuation_condition := arithmetic_valuation_of_algebra_condition lie_algebra_ring_condition

end finite_scale_index.BinaryPolynomial_1
