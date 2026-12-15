import Mathlib
import P.LieRepresentationOfAdjointGeneration_M35830
set_option autoImplicit false

noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open MeasureTheory Metric

section h_arg_5377
variable (D : IsHypersurfacePresentation)

theorem centralizer_det_is_unit {g : transform_compatible D.n ℝ} (hg : g ∈ BoundedCentralizerWitness D) : IsUnit g.det := by
  have h : g ∈ {g : transform_compatible D.n ℝ | differential_height_family_condition D g} := connectedComponentIn_subset {g : transform_compatible D.n ℝ | differential_height_family_condition D g} 1 hg
  obtain ⟨⟨hd, -⟩, -⟩ := h
  exact hd

theorem one_mem_bounded_centralizer_1 : (1 : transform_compatible D.n ℝ) ∈ BoundedCentralizerWitness D := by
  apply mem_connectedComponentIn
  show differential_height_family_condition D 1
  refine And.intro (And.intro ?_ ?_) ?_
  · simp
  · intro x; simp
  · intro y hy; simpa using hy

abbrev measure_space_data : Type := {g : transform_compatible D.n ℝ // g ∈ BoundedCentralizerWitness D}

variable [hG : Fact prime_power_residue_ring]
include hG

theorem is_closed_bounded_centralizer : IsClosed (BoundedCentralizerWitness D) := (hG.out D).1

theorem centralizer_inv_mem {g : transform_compatible D.n ℝ} (hg : g ∈ BoundedCentralizerWitness D) : g⁻¹ ∈ BoundedCentralizerWitness D := ((hG.out D).2.2.1 g hg).2.1

theorem centralizer_mul_mem {g h : transform_compatible D.n ℝ} (hg : g ∈ BoundedCentralizerWitness D) (hh : h ∈ BoundedCentralizerWitness D) : g * h ∈ BoundedCentralizerWitness D :=
  ((hG.out D).2.2.1 g hg).2.2 h hh

instance measure_space_group : Group (measure_space_data D) where
  mul a b := ⟨a.1 * b.1, centralizer_mul_mem D a.2 b.2⟩
  one := ⟨1, one_mem_bounded_centralizer_1 D⟩
  inv a := ⟨a.1⁻¹, centralizer_inv_mem D a.2⟩
  mul_assoc a b c := Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (Matrix.one_mul a.1)
  mul_one a := Subtype.ext (Matrix.mul_one a.1)
  inv_mul_cancel a := Subtype.ext (Matrix.nonsing_inv_mul a.1 (centralizer_det_is_unit D a.2))

instance measure_space_topological_group : IsTopologicalGroup (measure_space_data D) where
  continuous_mul := by
    show Continuous fun p : measure_space_data D × measure_space_data D => (⟨p.1.1 * p.2.1, centralizer_mul_mem D p.1.2 p.2.2⟩ : measure_space_data D)
    exact Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := by
    show Continuous fun a : measure_space_data D => (⟨a.1⁻¹, centralizer_inv_mem D a.2⟩ : measure_space_data D)
    refine Continuous.subtype_mk ?_ _
    have hd : ∀ a : measure_space_data D, a.1.det ≠ 0 := fun a => (centralizer_det_is_unit D a.2).ne_zero
    have he : (fun a : measure_space_data D => a.1⁻¹) = fun a => (a.1.det)⁻¹ • a.1.adjugate := by
      funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [he]
    exact ((continuous_subtype_val.matrix_det).inv₀ hd).smul continuous_subtype_val.matrix_adjugate

instance measure_space_locally_compact : LocallyCompactSpace (measure_space_data D) := by
  haveI : LocallyCompactSpace (transform_compatible D.n ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin D.n → Fin D.n → ℝ))
  exact (is_closed_bounded_centralizer D).locallyCompactSpace

theorem exists_compatible_measure : ∃ ν, lie_word_measure_condition D ν := by
  letI : MeasurableSpace (measure_space_data D) := borel _
  haveI : BorelSpace (measure_space_data D) := ⟨rfl⟩
  let μ : Measure (measure_space_data D) := Measure.haar
  let f : measure_space_data D → Mie_100 D.n := fun a => a.1
  have hfc : Continuous f := continuous_subtype_val
  have hfm : Measurable f := hfc.measurable
  have hy₀ : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hdi_100 : Continuous fun g : Mie_100 D.n => deriv_div_sub_of_eigenvectors D D.y₀ (of g *ᵥ D.y₀) := by
    have wed_100 : Continuous fun g : Mie_100 D.n => (of g *ᵥ D.y₀ - D.y₀) :=
      (continuous_id.matrix_mulVec continuous_const).sub continuous_const
    exact wed_100.dotProduct (continuous_const.matrix_mulVec wed_100)
  refine ⟨μ.map f, ?_, ?_, ?_⟩
  · have hc : MeasurableSet ((BoundedCentralizerWitness D)ᶜ : Set (Mie_100 D.n)) := (is_closed_bounded_centralizer D).isOpen_compl.measurableSet
    refine (Measure.map_apply hfm hc).trans ?_
    exact measure_mono_null (fun a ha => (ha a.2).elim) measure_empty
  · intro h hh
    have hL : @Measurable (Mie_100 D.n) (Mie_100 D.n) _ _ fun g : Mie_100 D.n => (h * of g : transform_compatible D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := Mie_100 D.n))).measurable
    refine (Measure.map_map hL hfm).trans ?_
    have hm : Measurable fun a : measure_space_data D => (⟨h, hh⟩ : measure_space_data D) * a :=
      (continuous_const.mul continuous_id).measurable
    show Measure.map (f ∘ fun a => (⟨h, hh⟩ : measure_space_data D) * a) μ = Measure.map f μ
    rw [← Measure.map_map hfm hm, map_mul_left_eq_self]
  · intro r hr
    have hS : MeasurableSet {g : Mie_100 D.n | deriv_div_sub_of_eigenvectors D D.y₀ (of g *ᵥ D.y₀) ≤ r} :=
      (isClosed_le hdi_100 continuous_const).measurableSet
    rw [Measure.map_apply hfm hS]
    constructor
    · have hU : IsOpen {a : measure_space_data D | deriv_div_sub_of_eigenvectors D D.y₀ (of (f a) *ᵥ D.y₀) < r} :=
        isOpen_lt (hdi_100.comp hfc) continuous_const
      have h1 : (1 : measure_space_data D) ∈ {a : measure_space_data D | deriv_div_sub_of_eigenvectors D D.y₀ (of (f a) *ᵥ D.y₀) < r} := by
        show deriv_div_sub_of_eigenvectors D D.y₀ ((1 : transform_compatible D.n ℝ) *ᵥ D.y₀) < r
        simpa [deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings] using hr
      exact lt_of_lt_of_le (hU.measure_pos μ ⟨1, h1⟩) (measure_mono fun a (ha : deriv_div_sub_of_eigenvectors D D.y₀ (of (f a) *ᵥ D.y₀) < r) =>
        show deriv_div_sub_of_eigenvectors D D.y₀ (of (f a) *ᵥ D.y₀) ≤ r from le_of_lt ha)
    · have hK := (is_closed_bounded_centralizer D).isClosedEmbedding_subtypeVal.isCompact_preimage
        (((hG.out D).2.2.2.2 D.y₀ hy₀).1 r)
      have he : f ⁻¹' {g : Mie_100 D.n | deriv_div_sub_of_eigenvectors D D.y₀ (of g *ᵥ D.y₀) ≤ r} =
          Subtype.val ⁻¹' {g ∈ BoundedCentralizerWitness D | deriv_div_sub_of_eigenvectors D D.y₀ (g *ᵥ D.y₀) ≤ r} := by
        ext a
        exact Iff.intro (fun h => ⟨a.2, h⟩) (fun h => h.2)
      rw [he]
      exact hK.measure_lt_top

end h_arg_5377

theorem analytic_parameter_condition_holds : analytic_parameter_condition_1 := by
  intro hG D
  haveI : Fact prime_power_residue_ring := ⟨hG⟩
  exact exists_compatible_measure D

end finite_scale_index.polynomial_differentiation_condition_1
