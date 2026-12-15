import P.IdealComapInvEqMap_M18127
import P.CompatiblePairingCone_M38855

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w_arith.Hyperbolic_1.IdealLocus

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

def is_regular_common_divisor_on_open (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] {n : ℕ} (am : Fin n → A) (l : Fin n) (W : X'.Opens)
    (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) : Prop :=
  (affine_chart_to_sections π ι W hW).hom (am l) ∈ nonZeroDivisors Γ(X', W) ∧
    ∀ m, (affine_chart_to_sections π ι W hW).hom (am l) ∣ (affine_chart_to_sections π ι W hW).hom (am m)

theorem pullback_chart_ideal_generators {π : X' ⟶ X} {J : X.IdealSheafData} {A : Type} [CommRing A]
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ} {am : Fin n → A}
    (blo_104 : chart_vanishing_ideal_1 J ι = Ideal.span (Set.range am)) (W₀ : X'.affineOpens)
    (h_loc_19809 : W₀.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) (f : Γ(X', W₀)) (hf : f ∈ nonZeroDivisors Γ(X', W₀))
    (local_valuation_transfer_of_variable_family : (J.comap π).ideal W₀ = Ideal.span {f}) (l : Fin n) (v : Γ(X', W₀))
    (wed_100 : (affine_chart_to_sections π ι W₀.1 h_loc_19809).hom (am l) = v * f) :
    is_regular_common_divisor_on_open π ι am l (X'.basicOpen v) ((X'.basicOpen_le v).trans h_loc_19809) := by
  set measure_parameter := affine_chart_to_sections π ι W₀.1 h_loc_19809 with hθ₀
  have hres := affine_chart_to_sections_restrict π ι (X'.basicOpen_le v) h_loc_19809
  set res := X'.presheaf.map (homOfLE (X'.basicOpen_le v)).op with h_arg_1379
  have hθ : ∀ a : A, (affine_chart_to_sections π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans h_loc_19809)).hom a =
      res.hom (measure_parameter.hom a) := by
    intro a
    rw [hres]
    rfl
  have hu : IsUnit (res.hom v) := X'.toRingedSpace.isUnit_res_basicOpen v
  have h_mem_1994 : res.hom f ∈ nonZeroDivisors Γ(X', X'.basicOpen v) := by
    have := W₀.2.isLocalization_basicOpen v
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers v) Γ(X', X'.basicOpen v) hf
  have h_exists_134 : ∀ m, ∃ s : Γ(X', W₀), measure_parameter.hom (am m) = s * f := by
    intro m
    have hmem : measure_parameter.hom (am m) ∈ (J.comap π).ideal W₀ := by
      rw [comap_ideal_eq_chart_map J π ι W₀ h_loc_19809, blo_104]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
    rw [local_valuation_transfer_of_variable_family, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  have hl : (affine_chart_to_sections π ι (X'.basicOpen v) ((X'.basicOpen_le v).trans h_loc_19809)).hom (am l) =
      res.hom v * res.hom f := by
    rw [hθ, wed_100, map_mul]
  refine ⟨?_, fun m => ?_⟩
  · rw [hl]
    exact mul_mem hu.mem_nonZeroDivisors h_mem_1994
  · rw [hl, hu.mul_left_dvd]
    obtain ⟨s, hs⟩ := h_exists_134 m
    rw [hθ, hs, map_mul]
    exact dvd_mul_left _ _

theorem chart_vanishing_of_span_generators {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    {A : Type} [CommRing A] {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι] {n : ℕ}
    {am : Fin n → A} (blo_104 : chart_vanishing_ideal_1 J ι = Ideal.span (Set.range am)) {x' : X'}
    (hx : x' ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    ∃ (l : Fin n) (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      x' ∈ W ∧ is_regular_common_divisor_on_open π ι am l W hW ∧ am l ≠ 0 := by
  obtain ⟨W₀, f, h_arg_4030, h_loc_19809, hf, local_valuation_transfer_of_variable_family⟩ := exists_local_regular_generator hπ.1 hx
  set measure_parameter := affine_chart_to_sections π ι W₀.1 h_loc_19809 with hθ₀
  have h_loc_17787 : ∀ m, measure_parameter.hom (am m) ∈ (J.comap π).ideal W₀ := by
    intro m
    rw [comap_ideal_eq_chart_map J π ι W₀ h_loc_19809, blo_104]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨m, rfl⟩)
  have h_exists_134 : ∀ m, ∃ s : Γ(X', W₀), measure_parameter.hom (am m) = s * f := by
    intro m
    have hmem := h_loc_17787 m
    rw [local_valuation_transfer_of_variable_family, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  choose s hs using h_exists_134
  have hfI : f ∈ (J.comap π).ideal W₀ := by
    rw [local_valuation_transfer_of_variable_family]
    exact Ideal.mem_span_singleton_self f
  rw [comap_ideal_eq_chart_map J π ι W₀ h_loc_19809, blo_104, Ideal.map_span, ← Set.range_comp,
    Ideal.mem_span_range_iff_exists_fun] at hfI
  obtain ⟨r, hr⟩ := hfI
  have hsum : (∑ m, r m * s m) * f = 1 * f := by
    rw [one_mul, Finset.sum_mul]
    conv_rhs => rw [← hr]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.comp_apply, mul_assoc]
    exact congrArg (r m * ·) (hs m).symm
  have bounded_field_representation_one : ∑ m, r m * s m = 1 :=
    (mem_nonZeroDivisors_iff_right.mp hf) _ (by rw [sub_mul, hsum, sub_self]) |> sub_eq_zero.mp
  have hlo_136 : Ideal.span (Set.range s) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← bounded_field_representation_one]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  have hcov := iSup_basicOpen_of_span_eq_top W₀.1 (Set.range s) hlo_136
  rw [← hcov] at h_arg_4030
  simp only [TopologicalSpace.Opens.mem_iSup, Set.mem_range] at h_arg_4030
  obtain ⟨_, ⟨l, rfl⟩, hxl⟩ := h_arg_4030
  have hN := pullback_chart_ideal_generators blo_104 W₀ h_loc_19809 f hf local_valuation_transfer_of_variable_family l (s l) (hs l)
  refine ⟨l, X'.basicOpen (s l), W₀.2.basicOpen (s l), _, hxl, hN, fun h0 => ?_⟩
  have h_loc_23187 := hN.1
  rw [h0, map_zero] at h_loc_23187
  have hsub : Subsingleton Γ(X', X'.basicOpen (s l)) := by
    refine ⟨fun a b => ?_⟩
    have ha := (mem_nonZeroDivisors_iff_right.mp h_loc_23187) a (mul_zero a)
    have hb := (mem_nonZeroDivisors_iff_right.mp h_loc_23187) b (mul_zero b)
    rw [ha, hb]
  have hlo_156 : (1 : Γ(X', X'.basicOpen (s l))) = 0 := Subsingleton.elim _ _
  have := congrArg (X'.presheaf.germ (X'.basicOpen (s l)) x' hxl).hom hlo_156
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end w_arith.Hyperbolic_1.IdealLocus
