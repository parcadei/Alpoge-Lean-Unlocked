import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

namespace bilinear_form_condition_last_and_sum

open Module IntermediateFieldIndependence_2 SaturatedSiegelFamilyData
open scoped NNReal Classical

variable {L Ω K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem valuation_le_of_mem_lattice (V : ValuationSubring K) (G : Finset W) (f : W →ₗ[K] K) {a : V.ValueGroup}
    (h : ∀ g ∈ G, V.valuation (f g) ≤ a) {w : W} (hw : w ∈ exists_kernel_vector_or_bounded_multiplier G V) : V.valuation (f w) ≤ a := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hy hz)
  | smul c y _ hy =>
    have : c • y = (c : K) • y := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hy

theorem eq_last_of_cast_succ_last_lt {r : ℕ} {j : Fin (r + 2)} (hj : (Fin.last r).castSucc < j) : j = Fin.last (r + 1) := by
  have := j.isLt
  rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hj
  exact Fin.ext (by rw [Fin.val_last]; omega)

def row_100 {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g : W) : W →ₗ[K] K :=
  e.repr g (Fin.last r).castSucc • e.coord (Fin.last (r + 1)) -
    e.repr g (Fin.last (r + 1)) • e.coord (Fin.last r).castSucc

theorem coordinate_det_eq_minor {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g h : W) :
    row_100 e g h = e.repr g (Fin.last r).castSucc * e.repr h (Fin.last (r + 1)) -
      e.repr g (Fin.last (r + 1)) * e.repr h (Fin.last r).castSucc := by
  simp [row_100]

variable [IsAlgClosed K] {r : ℕ} {G : Finset W} {e : Basis (Fin (r + 2)) K W} {M : Fin (r + 2) → is_metric_interpolant K}

theorem exists_max_last_coordinate_valuation (hS : ArithmeticHypotheses L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ hom_100 (M (Fin.last _)) V) ∧
      ∃ g ∈ G, V.valuation (e.repr g (Fin.last _)) = hom_100 (M (Fin.last _)) V := by
  obtain ⟨u, hu⟩ := exists_witt_coefficients_of_support_bound (M (Fin.last _)) V
  have hu0 := general_position_ne_zero hu
  rw [← general_position_iff.mp hu]
  have hle : ∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ V.valuation u := fun g hg =>
    (valuation_aeval_le_pow V hu0).2 (hS.2 V hV _ u _ hu ⟨g, Submodule.subset_span hg,
      fun j hj => absurd hj (not_lt.2 (Fin.le_last j)), rfl⟩)
  refine ⟨hle, ?_⟩
  obtain ⟨w, hw, -, hwu⟩ := hS.1 V hV _ u hu
  rcases G.eq_empty_or_nonempty with rfl | eva_108
  · exfalso
    have : w = 0 := by simpa [exists_kernel_vector_or_bounded_multiplier] using hw
    exact hu0 (by simp [← hwu, this])
  obtain ⟨g, hg, hmax⟩ := G.exists_max_image (fun g => V.valuation (e.repr g (Fin.last _))) eva_108
  refine ⟨g, hg, le_antisymm (hle g hg) ?_⟩
  have := valuation_le_of_mem_lattice V G (e.coord (Fin.last _)) (a := V.valuation (e.repr g (Fin.last _)))
    (fun g' hg' => by simpa using hmax g' hg') hw
  simpa [hwu] using this

theorem exists_lattice_vector_attaining_bound (hS : ArithmeticHypotheses L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ w ∈ exists_kernel_vector_or_bounded_multiplier G V, e.repr w (Fin.last _) = 0 →
      V.valuation (e.repr w (Fin.last r).castSucc) ≤ hom_100 (M (Fin.last r).castSucc) V) ∧
    ∃ w ∈ exists_kernel_vector_or_bounded_multiplier G V, e.repr w (Fin.last _) = 0 ∧
      V.valuation (e.repr w (Fin.last r).castSucc) = hom_100 (M (Fin.last r).castSucc) V := by
  obtain ⟨u, hu⟩ := exists_witt_coefficients_of_support_bound (M (Fin.last r).castSucc) V
  rw [← general_position_iff.mp hu]
  obtain ⟨w, hw, hz, hwu⟩ := hS.1 V hV _ u hu
  refine ⟨fun w' hw' h0 => (valuation_aeval_le_pow V (general_position_ne_zero hu)).2 (hS.2 V hV _ u _ hu ⟨w', hw', fun j hj => ?_, rfl⟩),
    w, hw, hz _ (Fin.castSucc_lt_last _), by rw [hwu]⟩
  rw [eq_last_of_cast_succ_last_lt hj]
  exact h0

theorem exists_group_pair_attaining_bound (hS : ArithmeticHypotheses L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, ∀ h ∈ G, V.valuation (row_100 e g h) ≤
      hom_100 (M (Fin.last _)) V * hom_100 (M (Fin.last r).castSucc) V) ∧
    ∃ g ∈ G, ∃ h ∈ G, V.valuation (row_100 e g h) =
      hom_100 (M (Fin.last _)) V * hom_100 (M (Fin.last r).castSucc) V := by
  obtain ⟨hle, g₁, hg₁, h₁⟩ := exists_max_last_coordinate_valuation hS hV
  obtain ⟨hle', w₀, hw₀, hl₀, h₀⟩ := exists_lattice_vector_attaining_bound hS hV
  set a := e.repr g₁ (Fin.last (r + 1)) with h_arg_1638
  have ha : a ≠ 0 := fun h => vanishing_bound_ne_zero (M _) V (by rw [← h₁, h, map_zero])
  have red : ∀ g ∈ G, ∃ α ∈ V, V.valuation (e.repr g (Fin.last r).castSucc -
      α * e.repr g₁ (Fin.last r).castSucc) ≤ hom_100 (M (Fin.last r).castSucc) V ∧
      e.repr g (Fin.last (r + 1)) = α * a := by
    intro g hg
    have hα : e.repr g (Fin.last (r + 1)) / a ∈ V := (valuation_aeval_le_pow V ha).1 (h₁ ▸ hle g hg)
    refine ⟨_, hα, ?_, by field_simp⟩
    have hmem : g - (e.repr g (Fin.last (r + 1)) / a) • g₁ ∈ exists_kernel_vector_or_bounded_multiplier G V :=
      Submodule.sub_mem _ (Submodule.subset_span hg) (smul_mem_integral_differential_span hα (Submodule.subset_span hg₁))
    have h0 : e.repr (g - (e.repr g (Fin.last (r + 1)) / a) • g₁) (Fin.last _) = 0 := by
      simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← h_arg_1638]
      field_simp
      ring
    simpa using hle' _ hmem h0
  have key : ∀ γ ∈ V, ∀ y : K, V.valuation y ≤ hom_100 (M (Fin.last r).castSucc) V →
      V.valuation (γ * a * y) ≤ hom_100 (M (Fin.last _)) V * hom_100 (M (Fin.last r).castSucc) V := by
    intro γ hγ y hy
    rw [map_mul, map_mul, mul_assoc, h₁]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hγ)).trans (mul_le_mul' le_rfl hy)
  have height_linear_forms_le : ∀ g ∈ G, ∀ h ∈ G, V.valuation (row_100 e g h) ≤
      hom_100 (M (Fin.last _)) V * hom_100 (M (Fin.last r).castSucc) V := by
    intro g hg h hh
    obtain ⟨α, hα, hg', hgl⟩ := red g hg
    obtain ⟨β, hβ, hh', h_loc_23988⟩ := red h hh
    have e1 : row_100 e g h = β * a * (e.repr g (Fin.last r).castSucc - α * e.repr g₁ (Fin.last r).castSucc) -
        α * a * (e.repr h (Fin.last r).castSucc - β * e.repr g₁ (Fin.last r).castSucc) := by
      rw [coordinate_det_eq_minor, hgl, h_loc_23988]; ring
    rw [e1]
    exact (V.valuation.map_sub _ _).trans (max_le (key β hβ _ hg') (key α hα _ hh'))
  refine ⟨height_linear_forms_le, g₁, hg₁, ?_⟩
  have hw : V.valuation (row_100 e g₁ w₀) = hom_100 (M (Fin.last _)) V * hom_100 (M (Fin.last r).castSucc) V := by
    rw [coordinate_det_eq_minor, hl₀, mul_zero, zero_sub, Valuation.map_neg, map_mul, ← h_arg_1638, h₁, h₀]
  obtain ⟨h, hh, hmax⟩ := G.exists_mem_eq_sup ⟨g₁, hg₁⟩ fun h => V.valuation (row_100 e g₁ h)
  refine ⟨h, hh, le_antisymm (height_linear_forms_le g₁ hg₁ h hh) ?_⟩
  rw [← hw, ← hmax]
  exact valuation_le_of_mem_lattice V G (row_100 e g₁) (fun h' hh' => Finset.le_sup (f := fun h => V.valuation (row_100 e g₁ h)) hh') hw₀

omit [IsAlgClosed K] in
theorem intersection_bound_of_valuation_bounds [IsAlgClosed K] {t : Ω} {x : K} {B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ} (hB : SymmetricIntersectionLaws L t x B)
    {ι : Type} [Fintype ι] (s : ι → K) (D : is_metric_interpolant K) (h : ∀ V : ValuationSubring K, Over L Ω V →
      (∀ i, V.valuation (s i) ≤ hom_100 D V) ∧ ∃ i, V.valuation (s i) = hom_100 D V) :
    bilinear_form_condition L Ω B D := by
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := (h ⊤ fun _ => ValuationSubring.mem_top _).2
    exact vanishing_bound_ne_zero D ⊤ (by rw [← hi]; simp)
  have h_loc_19963 : SamePowerClasses L Ω D (exists_multiple_of_eigenvalue_mem s) := fun V hV => by
    rw [valuation_bound_eq_sup hs]
    obtain ⟨hle, i, hi⟩ := h V hV
    exact le_antisymm (hi.symm.le.trans (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)))
      (Finset.sup_le fun j _ => hle j)
  obtain ⟨S, -, hS⟩ := transport_mem_compact_chart hs
  intro E hE
  rw [hB.symm, h_loc_19963.polynomial_expression_bound_map_of_monomials.right hB E, hS, hB.symm]
  exact hB.valued_matrix_criterion_1 S E hE

end bilinear_form_condition_last_and_sum

theorem valuation_intersection_condition_holds : valuation_intersection_condition := by
  intro _ _ _ L Ω K _ _ _ _ _ t x _ hx B hB W _ _ r G e M hS
  have := hx.closed
  refine ⟨bilinear_form_condition_last_and_sum.intersection_bound_of_valuation_bounds hB (fun g : G => e.repr g.1 (Fin.last _)) _ fun V hV => ?_,
    bilinear_form_condition_last_and_sum.intersection_bound_of_valuation_bounds hB (fun p : G × G => bilinear_form_condition_last_and_sum.row_100 e p.1.1 p.2.1) _ fun V hV => ?_⟩
  · obtain ⟨hle, g, hg, h⟩ := bilinear_form_condition_last_and_sum.exists_max_last_coordinate_valuation hS hV
    exact ⟨fun i => hle i.1 i.2, ⟨g, hg⟩, h⟩
  · obtain ⟨hle, g, hg, h, hh, e1⟩ := bilinear_form_condition_last_and_sum.exists_group_pair_attaining_bound hS hV
    rw [SaturatedSiegelFamilyData.vanishing_bound_add]
    exact ⟨fun p => hle p.1.1 p.1.2 p.2.1 p.2.2, (⟨g, hg⟩, ⟨h, hh⟩), e1⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
