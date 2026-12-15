import P.FieldPointFunctor_M95514

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.weierstrass_arithmetic_condition_11
open CategoryTheory Limits AlgebraicGeometry MvPolynomial NumberFieldEmbeddings_1

variable {O ι F : Type} [CommRing O] [Field F] {f : MvPolynomial ι O} (M : PolynomialSchemeCharts (Ideal.span {f}))

abbrev polynomial_aux_type (k : ι) (q : MvPolynomial ι O) : Type := Localization.Away (M.exists_nonzero_integer_specialization k q)

def adjoin_ratios_of_span (k : ι) (p : ι → MvPolynomial ι O) (i : ι) : MvPolynomial ι O →+* polynomial_aux_type M k (p i) :=
  eval₂Hom ((algebraMap (M.ring k) (polynomial_aux_type M k (p i))).comp ((M.exists_nonzero_integer_specialization k).comp C))
    fun j => IsLocalization.Away.invSelf (M.exists_nonzero_integer_specialization k (p i)) * algebraMap _ _ (M.exists_nonzero_integer_specialization k (p j))

abbrev local_sq_error_cutoff_estimate (k : ι) (q : MvPolynomial ι O) : Spec (.of (polynomial_aux_type M k q)) ⟶ M.space.left :=
  Spec.map (CommRingCat.ofHom (algebraMap (M.ring k) (polynomial_aux_type M k q))) ≫ M.exists_chart_for_parameter_fiber k

theorem map_specialization_eq_eval {k : ι} (a : M.ring k →+* F) (q : MvPolynomial ι O) :
    a (M.exists_nonzero_integer_specialization k q) = eval₂ (a.comp ((M.exists_nonzero_integer_specialization k).comp C)) (fun i => a (M.exists_nonzero_integer_specialization k (X i))) q :=
  RingHom.congr_fun (show a.comp (M.exists_nonzero_integer_specialization k) = eval₂Hom _ _ from ringHom_ext (by simp) (by simp)) q

theorem exists_ratio_specialization {k i : ι} {p : ι → MvPolynomial ι O} (t : polynomial_aux_type M k (p i) →+* F) :
    ∃ e y, point_coordinate_condition M (Spec.map (CommRingCat.ofHom t) ≫ local_sq_error_cutoff_estimate M k (p i)) e y ∧ eval₂ e y (p i) ≠ 0 ∧
      t.comp (adjoin_ratios_of_span M k p i) = eval₂Hom e ((eval₂ e y (p i))⁻¹ • fun j => eval₂ e y (p j)) := by
  have one := congrArg t (IsLocalization.Away.mul_invSelf (S := polynomial_aux_type M k (p i)) (M.exists_nonzero_integer_specialization k (p i)))
  rw [map_mul, map_one] at one
  refine ⟨_, _, ⟨k, 1, t.comp (algebraMap _ _), by rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc],
    fun _ => (RingHom.comp_apply _ ((M.exists_nonzero_integer_specialization k).comp C) _).symm, fun _ => (one_mul _).symm⟩, ?_, ?_⟩
  · rw [← map_specialization_eq_eval]
    exact left_ne_zero_of_mul_eq_one one
  · simp only [← map_specialization_eq_eval]
    exact ringHom_ext (by simp [adjoin_ratios_of_span]) fun j => by simp [adjoin_ratios_of_span, eq_inv_of_mul_eq_one_right one]

theorem point_coordinate_condition_smul {Q : Spec (.of F) ⟶ M.space.left} {e : O →+* F} {y : ι → F} (h : point_coordinate_condition M Q e y) {c : F} (hc : c ≠ 0) :
    point_coordinate_condition M Q e (c • y) := by
  obtain ⟨k, u, α, h₁, h₂, h₃⟩ := h
  exact ⟨k, Units.mk0 c hc * u, α, h₁, h₂, fun i => by simp [h₃, mul_assoc]⟩

theorem exists_map_of_embedding_families : PrimitiveElementPresentation := by
  intro O ι _ f d₀ M hf hP N d p red hp h
  have := M.proper
  have exists_computable_phase_bound : ∀ k α i, adjoin_ratios_of_span M k (p α) i f = 0 := fun k α i => by
    have : IsReduced (Spec (.of (polynomial_aux_type M k (p α i)))) := isReduced_of_isOpenImmersion (local_sq_error_cutoff_estimate M k (p α i))
    have : _root_.IsReduced (polynomial_aux_type M k (p α i)) := (affine_isReduced_iff (.of _)).1 this
    refine (nilpotent_iff_mem_prime.2 fun J blo_104 => ?_).eq_zero
    obtain ⟨e, y, h_arg_6225, -, q⟩ := exists_ratio_specialization M (algebraMap (polynomial_aux_type M k (p α i)) J.ResidueField)
    obtain ⟨y₀, exists_map_of_commuting_action, -⟩ := (hP _ _).2 e y h_arg_6225
    obtain ⟨⟨z, finite_of_separating_valuations, hz⟩, -⟩ := h _ e y y₀ exists_map_of_commuting_action
    obtain ⟨t, ht⟩ := hz α
    rw [← Ideal.algebraMap_residueField_eq_zero, ← RingHom.comp_apply, q, ht, smul_smul, coe_eval₂Hom,
      is_dependent_over_set.eval2_smul_of_is_homogeneous_1 e hf, finite_of_separating_valuations, mul_zero]
  choose u hu using fun k α i => M.lift i _ (adjoin_ratios_of_span M k (p α) i)
    (by rw [adjoin_ratios_of_span, eval₂Hom_X', mul_comm, IsLocalization.Away.mul_invSelf]) fun q hq =>
      (Ideal.span_le (I := RingHom.ker _)).2 (Set.singleton_subset_iff.2 (exists_computable_phase_bound k α i)) hq
  have val : ∀ (F : Type) [Field F] k α i (t : Spec (.of F) ⟶ Spec (.of (polynomial_aux_type M k (p α i)))) e y β,
      point_coordinate_condition M (t ≫ local_sq_error_cutoff_estimate M k (p α i)) e y → (fun j => eval₂ e y (p β j)) ≠ 0 →
        point_coordinate_condition M (t ≫ Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.exists_chart_for_parameter_fiber i) e fun j => eval₂ e y (p β j) := by
    intro F _ k α i t e y β h_arg_11001 ne
    obtain ⟨t, rfl⟩ := Spec.map_surjective t
    obtain ⟨e', y', h_arg_6225, n, q⟩ := exists_ratio_specialization M t.hom
    obtain ⟨y₀, exists_map_of_commuting_action, b₀, pr⟩ := (hP _ _).2 e y h_arg_11001
    obtain rfl : e' = e := congrArg CommRingCat.Hom.hom (Spec.map_injective (((hP _ _).2 e' y' h_arg_6225).2.2.1.symm.trans b₀))
    obtain ⟨c, rfl⟩ := (pr _ _ h_arg_6225).1 rfl
    obtain ⟨⟨z, -, hz⟩, -⟩ := h _ e' y y₀ exists_map_of_commuting_action
    obtain ⟨s, hs⟩ := hz α
    obtain ⟨r, hr⟩ := hz β
    have v : ∀ j, eval₂ e' (c • y) (p α j) = c ^ d α * s * z j := fun j => by
      rw [is_dependent_over_set.eval2_smul_of_is_homogeneous_1 e' (hp α j), congrFun hs j, mul_assoc]
      rfl
    have z₀ := right_ne_zero_of_mul (v i ▸ n)
    have a₀ := left_ne_zero_of_mul (v i ▸ n)
    rw [← hu] at q
    rw [hr] at ne ⊢
    refine point_coordinate_condition_smul M ⟨i, Units.mk0 _ z₀, t.hom.comp (u k α i), by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]; rfl, fun o => ?_, fun j => ?_⟩ (left_ne_zero_of_smul ne)
    · exact (RingHom.congr_fun q _).trans (eval₂Hom_C _ _ _)
    · rw [show (t.hom.comp (u k α i)) _ = _ from RingHom.congr_fun q _, eval₂Hom_X', Pi.smul_apply, v, v, smul_eq_mul,
        Units.val_mk0, inv_mul_eq_div, mul_div_mul_left _ _ a₀, mul_div_cancel₀ _ z₀]
  have fac : ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left) e y α, point_coordinate_condition M Q e y →
      (fun j => eval₂ e y (p α j)) ≠ 0 → ∃ k i t, Q = t ≫ local_sq_error_cutoff_estimate M k (p α i) := by
    rintro F _ _ e y α ⟨k, c, a, rfl, h₂, h₃⟩ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    obtain rfl : a.comp ((M.exists_nonzero_integer_specialization k).comp C) = e := RingHom.ext h₂
    rw [show y = (c : F) • fun i => a (M.exists_nonzero_integer_specialization k (X i)) from _root_.funext h₃, is_dependent_over_set.eval2_smul_of_is_homogeneous_1 _ (hp α i), ← map_specialization_eq_eval] at hi
    exact ⟨k, i, Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift _ (right_ne_zero_of_mul hi).isUnit)), by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]⟩
  have some : ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), ∃ e y α, point_coordinate_condition M Q e y ∧
      (fun j => eval₂ e y (p α j)) ≠ 0 := fun F _ Q => by
    obtain ⟨e, y, h_arg_11001⟩ := (hP F Q).1
    obtain ⟨y₀, exists_map_of_commuting_action, -⟩ := (hP F Q).2 e y h_arg_11001
    obtain ⟨α, hα⟩ := (h F e y y₀ exists_map_of_commuting_action).2
    exact ⟨e, y, α, h_arg_11001, Function.ne_iff.2 hα⟩
  have base : ∀ k α i, (Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.exists_chart_for_parameter_fiber i) ≫ M.space.hom =
      local_sq_error_cutoff_estimate M k (p α i) ≫ M.space.hom := fun k α i => by
    rw [Category.assoc, Category.assoc, M.chart_comp_structure, M.chart_comp_structure, Eff_100.specMap_1, Eff_100.specMap_1, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, hu, adjoin_ratios_of_span,
      eval₂Hom_comp_C]
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (ι × Fin N × ι) _ (fun a => local_sq_error_cutoff_estimate M a.1 (p a.2.1 a.2.2))
    fun x => by
      obtain ⟨e, y, α, h_arg_11001, ne⟩ := some _ (M.space.left.fromSpecResidueField x)
      obtain ⟨k, i, t, ht⟩ := fac _ _ e y α h_arg_11001 ne
      exact ⟨(k, α, i), t default, by
        rw [← Scheme.Hom.comp_apply, ← ht]
        exact Scheme.fromSpecResidueField_apply _ _⟩
  have agree : ∀ k α i l β j, pullback.fst (local_sq_error_cutoff_estimate M k (p α i)) (local_sq_error_cutoff_estimate M l (p β j)) ≫
      Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.exists_chart_for_parameter_fiber i =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (u l β j)) ≫ M.exists_chart_for_parameter_fiber j := fun k α i l β j => by
    have := isReduced_of_isOpenImmersion (pullback.fst (local_sq_error_cutoff_estimate M k (p α i)) (local_sq_error_cutoff_estimate M l (p β j)) ≫ local_sq_error_cutoff_estimate M k (p α i))
    refine ext_of_fromSpecResidueField_eq _ _ M.space.hom _ dense_univ (fun x _ => ?_) ?_
    · have key : ∀ (F : Type) [Field F] (t : Spec (.of F) ⟶ pullback (local_sq_error_cutoff_estimate M k (p α i)) (local_sq_error_cutoff_estimate M l (p β j))),
          (t ≫ pullback.fst _ _) ≫ Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.exists_chart_for_parameter_fiber i =
            (t ≫ pullback.snd _ _) ≫ Spec.map (CommRingCat.ofHom (u l β j)) ≫ M.exists_chart_for_parameter_fiber j := fun F _ t => by
        obtain ⟨e, y, γ, h_arg_11001, ne⟩ := some F ((t ≫ pullback.fst _ _) ≫ local_sq_error_cutoff_estimate M k (p α i))
        have v₁ := val F k α i _ e y γ h_arg_11001 ne
        rw [Category.assoc t, pullback.condition, ← Category.assoc t] at h_arg_11001
        exact (((hP F _).2 _ _ (val F l β j _ e y γ h_arg_11001 ne)).2.2.2 _ _ v₁).2 ⟨1, (one_smul _ _).symm⟩
      exact (Category.assoc _ _ _).symm.trans ((key _ (Scheme.fromSpecResidueField _ x)).trans (Category.assoc _ _ _))
    · rw [Category.assoc, Category.assoc (pullback.snd _ _), base, base, pullback.condition_assoc]
  obtain ⟨g, hg⟩ : ∃ g : M.space.left ⟶ M.space.left, ∀ k α i,
      local_sq_error_cutoff_estimate M k (p α i) ≫ g = Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.exists_chart_for_parameter_fiber i :=
    ⟨𝒰.glueMorphisms (fun a => Spec.map (CommRingCat.ofHom (u a.1 a.2.1 a.2.2)) ≫ M.exists_chart_for_parameter_fiber a.2.2)
      fun a b => agree a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2, fun k α i => 𝒰.ι_glueMorphisms _ _ (k, α, i)⟩
  refine ⟨Over.homMk g (𝒰.hom_ext _ _ fun a => (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ M.space.hom) (hg a.1 a.2.1 a.2.2)).trans (base a.1 a.2.1 a.2.2))), fun F _ Q e y α h_arg_11001 ne => ?_⟩
  obtain ⟨k, i, t, rfl⟩ := fac F Q e y α h_arg_11001 ne
  change point_coordinate_condition M (_ ≫ g) e _
  rw [Category.assoc t, hg]
  exact val F k α i t e y α h_arg_11001 ne

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.weierstrass_arithmetic_condition_11
