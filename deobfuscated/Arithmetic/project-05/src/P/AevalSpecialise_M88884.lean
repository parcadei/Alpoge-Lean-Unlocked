module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378
public import P.ExistsDisjointReindexing_M26066
public import P.AevalSmulOfIsHomogeneous_M54106
public import P.ValueDerivationAdd_M94844
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open MvPolynomial w_arith.V.EffectiveForm_1

namespace orbit_label_condition

variable (S : SmoothHomogeneousPresentation)

def specialise_1 (θ : S.k) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) : MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (fun i : Option (Fin (S.r + 1)) => i.elim (C (algebraMap S.k S.E θ)) X) a

theorem aeval_specialise (θ : S.k) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (z : Fin (S.r + 1) → L) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval z (specialise_1 S θ a) = aeval (fun i => i.elim (algebraMap S.k L θ) z) a := by
  rw [specialise_1, ← AlgHom.restrictScalars_apply ℤ (aeval z), comp_aeval_apply]
  refine congrArg (fun w => aeval w a) (funext fun i => ?_)
  cases i with
  | none => simp [IsScalarTower.algebraMap_apply S.k S.E L]
  | some l => simp

theorem point_derivation_base_change {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (ι : K₀ →ₐ[S.E] Ω) (P₀ : S.G.FieldValuedPoint K₀)
    {D : Derivation S.E K₀ K₀} (hD : derivation_coordinate_condition_1 (fun U : Derivation S.E K₀ K₀ => S.point_derivation_coordinate U P₀) D)
    {D' : Derivation S.E Ω Ω} (hD' : ∀ c, D' (ι c) = ι (D c)) :
    derivation_coordinate_condition_1 (fun V : Derivation S.E Ω Ω => S.point_derivation_coordinate V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) D' := by
  set W := Submodule.span Ω (Set.range fun (U : Derivation S.E K₀ K₀) (_ : Unit) a => ι (S.point_derivation_coordinate U P₀ a))
  have key : ∀ v ∈ W, (fun i a => D' (v i a)) ∈ W := by
    intro v wed_100
    induction wed_100 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U, rfl⟩ := hx
      obtain ⟨U', hU'⟩ := hD U
      refine Submodule.subset_span ⟨U', funext fun _ => funext fun a => ?_⟩
      rw [hD']
      exact congrArg ι (congrFun hU' a).symm
    | zero =>
      convert W.zero_mem using 1
      funext i a
      simp
    | add x y _ _ hx hy =>
      convert W.add_mem hx hy using 1
      funext i a
      simp
    | smul c x hxW hx =>
      convert W.add_mem (W.smul_mem c hx) (W.smul_mem (D' c) hxW) using 1
      funext i a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
      ring
  intro V
  have hV : (fun _ : Unit => S.point_derivation_coordinate V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) ∈ W :=
    (S.exists_derivation_iff_mem_span ι (fun _ : Unit => P₀) _).1 ⟨V, fun _ => rfl⟩
  obtain ⟨V', hV'⟩ := (S.exists_derivation_iff_mem_span ι (fun _ : Unit => P₀) _).2 (key _ hV)
  exact ⟨V', funext fun a => (congrFun (hV' ()) a).symm⟩

end orbit_label_condition

theorem reduce_div_eq (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.FieldPointCoordinateData g θ P o ξ C)
    {H : AddSubgroup (S.G.FieldValuedPoint S.E)} (hH : H ≤ S.point_subgroup P) (height_ratio_le : add_subgroup_condition H)
    {a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ} {f : Ω} (hf : f ∈ C)
    (hab : f * aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) b = aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) a)
    {p : S.G.FieldValuedPoint S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.BaseChangeCompatibility x) (hx : is_specialization_over S.E ξ x)
    {s : S.G.FieldValuedPoint S.E} (hs : s ∈ H) (hy : (p + s).BaseChangeCompatibility y) (hyo : y o = 1)
    (hbx : aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b ≠ 0)
    (hby : aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b ≠ 0) :
    aeval (fun i => i.elim (algebraMap S.k S.E θ) x) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b =
      aeval (fun i => i.elim (algebraMap S.k S.E θ) y) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b := by
  classical
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.exists_field_of_definition P
  have h_loc_18392 := hgen
  obtain ⟨o', coordinate_values, h_loc_9530, h_loc_24402, -⟩ := h_loc_18392
  have h_loc_22196 : P.BaseChangeCompatibility fun l => K₀.val (coordinate_values l) := by
    rw [← hP₀]
    exact S.G.base_change_compatibility_map S.homogeneous (K₀.val.restrictScalars S.k) h_loc_24402
  obtain ⟨u, -, h_loc_24173⟩ := h_loc_22196.exists_nonzero_smul_of_common_image Γ.is_unit_of_invertible_change
  have hu1 : 1 = u * K₀.val (coordinate_values o) := by
    have h := congrFun h_loc_24173 o
    rwa [Γ.reindex_auxiliary_polynomial.2.1] at h
  have h_loc_1723 : coordinate_values o ≠ 0 := fun h0 => by simp [h0] at hu1
  set h_loc_13854 : Fin (S.r + 1) → K₀ := fun l => coordinate_values l / coordinate_values o with h_arg_5004
  have h_loc_7967 : (fun l => K₀.val (h_loc_13854 l)) = ξ := by
    funext l
    have h1 : ξ l = u * K₀.val (coordinate_values l) := congrFun h_loc_24173 l
    have eva_108 : K₀.val (coordinate_values o) ≠ 0 := (map_ne_zero _).2 h_loc_1723
    rw [h_arg_5004, map_div₀, div_eq_iff eva_108, h1]
    linear_combination K₀.val (coordinate_values l) * hu1
  have h_loc_4061 : P₀.BaseChangeCompatibility h_loc_13854 := by
    convert h_loc_24402.smul (inv_ne_zero h_loc_1723) using 1
    funext l
    simp [h_arg_5004, div_eq_inv_mul]
  have h_loc_19135 : h_loc_13854 o = 1 := div_self h_loc_1723
  have hcoe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, K₀.val (aeval h_loc_13854 q) = aeval ξ q := fun q => by
    rw [comp_aeval_apply, h_loc_7967]
  set a' := orbit_label_condition.specialise_1 S θ a
  set b' := orbit_label_condition.specialise_1 S θ b
  have h_loc_25016 : aeval ξ b' ≠ 0 := fun h => hbx (by rw [← orbit_label_condition.aeval_specialise]; exact hx _ h)
  have hfab : f = aeval ξ a' / aeval ξ b' := by
    rw [eq_div_iff h_loc_25016, orbit_label_condition.aeval_specialise, orbit_label_condition.aeval_specialise]
    exact hab
  set f₀ : K₀ := aeval h_loc_13854 a' / aeval h_loc_13854 b' with h_arg_10807
  have hf₀ : K₀.val f₀ = f := by rw [h_arg_10807, map_div₀, hcoe, hcoe, hfab]
  obtain ⟨CK, hN, hCK⟩ :=
    intermediate_number_field_condition_3.scalar_tower_dimension_comparison (k := S.k) (ω := S.ω) (E := S.E) (K := K₀) S.closed h_loc_9530
  have h_loc_21805 : ∀ U : Derivation S.E K₀ K₀, S.point_derivation_coordinate U P₀ = intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o' coordinate_values U :=
    fun U => funext fun a => S.G.sum_assignment_terms S.homogeneous a _ h_loc_24402 h_loc_9530
  have h_loc_5765 : ∀ D : Derivation S.E K₀ K₀,
      derivation_coordinate_condition_1 (intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o' coordinate_values) D → D f₀ = 0 := by
    intro D hD
    have h_loc_17076 : derivation_coordinate_condition_1 (fun U : Derivation S.E K₀ K₀ => S.point_derivation_coordinate U P₀) D := by
      intro U
      obtain ⟨U', hU'⟩ := hD U
      exact ⟨U', by simpa only [h_loc_21805] using hU'⟩
    obtain ⟨D', hD'⟩ := IntegralExtensions_2.exists_derivation_extension_of_char_zero (E := S.E) (C := K₀) (K := Ω) D
    have hst := orbit_label_condition.point_derivation_base_change S K₀.val P₀ h_loc_17076 (D' := D') fun c => hD' c
    rw [hP₀] at hst
    have hu : ∀ i, D' (algebraMap C Ω (Γ.u i)) = 0 := (Γ.stationary D').1 hst
    have analytic_geometry : D' f = 0 :=
      IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D'.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure f).1 ⟨⟨f, hf⟩, rfl⟩)
    have h1 := hD' f₀
    rw [show algebraMap K₀ Ω f₀ = K₀.val f₀ from rfl, hf₀, analytic_geometry] at h1
    exact (algebraMap K₀ Ω).injective (h1.symm.trans (map_zero _).symm)
  have h_mem_298 : f₀ ∈ CK := hCK f₀ h_loc_5765
  have hstab : S.point_subgroup P = S.point_subgroup P₀ := by
    rw [← hP₀, SmoothHomogeneousPresentation.point_subgroup, SmoothHomogeneousPresentation.point_subgroup, S.witt_polynomials_map_invariant]
  have hHs : H ≤ S.point_subgroup P₀ := hstab ▸ hH
  obtain ⟨T, hT⟩ := SmoothHomogeneousPresentation.projective_polynomial_condition.exists_translation_action S hgen
  set τ : K₀ →ₐ[S.E] K₀ := (T (.ofAdd ⟨s, hHs hs⟩) : K₀ →ₐ[S.E] K₀)
  have hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P₀ = P₀ + S.const K₀ s := hT ⟨s, hHs hs⟩
  have h_loc_12027 : τ f₀ = f₀ :=
    valuation_radius_bound_one_criterion.fixed_of_translation_on_constants S hgen hHs height_ratio_le h_loc_9530 h_loc_24402 CK hN hs τ hτ f₀ h_mem_298
  have hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval h_loc_13854 q = 0 → eval x q = 0 := fun q hq => by
    rw [← aeval_eq_eval]
    exact hx q (by rw [← hcoe, hq, map_zero])
  have h_loc_9997 : eval x b' ≠ 0 := by rwa [← aeval_eq_eval, orbit_label_condition.aeval_specialise]
  have h_ne_zero_868 : eval y b' ≠ 0 := by rwa [← aeval_eq_eval, orbit_label_condition.aeval_specialise]
  have key := valuation_radius_bound_one_criterion.base_change_at_identity S h_loc_4061 h_loc_19135 τ hτ h_loc_12027 hp hrel hy hyo h_loc_9997 h_ne_zero_868
  simp only [← aeval_eq_eval, a', b', orbit_label_condition.aeval_specialise] at key
  exact key

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
