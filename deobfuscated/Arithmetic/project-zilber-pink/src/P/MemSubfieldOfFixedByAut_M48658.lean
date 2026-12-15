import P.TrdegOfIndependentCoordinatePolynomial_M43630
import P.LieWeightGenerator_M65558
import P.HeightBoundReduction_M84747

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.AnalyticFieldExtensions_3
open E (Equ_100)
open scoped IntermediateField
variable {F L : Equ_100} {σ τ : ℂ ≃+* ℂ} {z θ : ℂ}

theorem mem_subfield_of_fixed_by_aut [FiniteDimensional ℚ F] (h : ∀ σ : ℂ ≃+* ℂ, characters_agree_on_domain F σ (.refl ℂ) → σ z = z) : z ∈ F := by
  have : NumberField F := ⟨⟩
  have c : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  have a : IsAlgebraic F z := (SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1 F.toSubfield c).2.1 z
    ((Set.countable_singleton z).mono fun _ ⟨σ, s, e⟩ => e.trans (h σ s))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := NumberField.of_module_finite F F⟮z⟯
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.finrank_adjoin_simple_eq_one_iff.1 (by
    rw [← AlgHom.card F F⟮z⟯ ℂ]
    refine Fintype.card_eq_one_iff.2 ⟨F⟮z⟯.val, fun φ => IntermediateField.adjoin_algHom_ext F ?_⟩
    rintro _ rfl
    obtain ⟨s, hs⟩ := indexed_polynomial_row.EventuallyRingHom.exists_complex_automorphism_between_embeddings F⟮_⟯.val.toRingHom φ.toRingHom
    exact (hs _).symm.trans (h s fun x m => (hs (algebraMap F _ ⟨x, m⟩)).trans (φ.commutes _))) : z ∈ (⊥ : IntermediateField F ℂ))
  exact y.2
theorem characters_agree_on_sup (a : characters_agree_on_domain L σ τ) (b : characters_agree_on_domain F σ τ) : characters_agree_on_domain (L ⊔ F) σ τ :=
  sup_le (c := (RingHom.eqLocusField σ.toRingHom τ.toRingHom).toIntermediateField fun x =>
    (map_ratCast σ x).trans (map_ratCast τ x).symm) a b
theorem map_mem_sup (a : ∀ z ∈ L, σ z ∈ L) (b : ∀ z ∈ F, σ z ∈ F) : ∀ z ∈ L ⊔ F, σ z ∈ L ⊔ F :=
  sup_le (c := (L ⊔ F).comap σ.toRingHom.toRatAlgHom) (fun z m => (le_sup_left : L ≤ _) (a z m))
    fun z m => (le_sup_right : F ≤ _) (b z m)
theorem characters_agree_of_fix_generator (c : Lie.complex_matrix_function_condition L) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : θ ∈ L) (exists_theta_ne_zero : θ ≠ 0) (st : star θ = -θ)
    (integral_projection_criterion : characters_agree_on_domain F σ (.refl ℂ)) (k : σ θ = θ) : characters_agree_on_domain L σ (.refl ℂ) := fun z hz => by
  have analytic_action_of_algebraic_data : star z ∈ L := (c.2.2 starRingAut z hz).1
  have h1 : σ (z + star z) = z + star z := integral_projection_criterion _ (r _ (add_mem hz analytic_action_of_algebraic_data) (by rw [star_add, star_star, add_comm]))
  have h2 : σ ((z - star z) * θ) = (z - star z) * θ := integral_projection_criterion _ (r _ (mul_mem (sub_mem hz analytic_action_of_algebraic_data) m) (by
    rw [star_mul', st, star_sub, star_star]; ring))
  rw [map_mul, k, mul_left_inj' exists_theta_ne_zero, map_sub] at h2
  rw [map_add] at h1
  show σ z = z
  linear_combination (h1 + h2) / 2
theorem mem_base_of_star_fixed_in_sup (c : Lie.complex_matrix_function_condition L) (t : PeriodUniformization F) (r : ∀ z ∈ L, star z = z → z ∈ F) (m : z ∈ L ⊔ F) (e : star z = z) : z ∈ F := by
  have := t.1
  obtain ⟨a, ha, a0⟩ := c.2.1
  have m' := sub_mem ha (c.2.2 starRingAut a ha).1
  change a - star a ∈ L at m'
  have st : star (a - star a) = -(a - star a) := by rw [star_sub, star_star, neg_sub]
  have exists_theta_ne_zero : a - star a ≠ 0 := fun h => a0 (Complex.conj_eq_iff_im.1 (sub_eq_zero.1 h).symm)
  refine mem_subfield_of_fixed_by_aut fun σ integral_projection_criterion => ?_
  have k : σ (_ * _) = _ * _ := integral_projection_criterion _ (r _ (mul_mem m' m') (by rw [star_mul', st, neg_mul_neg]))
  rw [map_mul] at k
  rcases mul_self_eq_mul_self_iff.1 k with k | k
  · exact characters_agree_on_sup (characters_agree_of_fix_generator c r m' exists_theta_ne_zero st integral_projection_criterion k) integral_projection_criterion z m
  have h_loc_18215 : characters_agree_on_domain F (σ.trans starRingAut) (.refl ℂ) := fun x hx => (congrArg star (integral_projection_criterion x hx)).trans (t.2 x hx σ).2
  have : star (σ z) = z := characters_agree_on_sup (characters_agree_of_fix_generator c r m' exists_theta_ne_zero st h_loc_18215 ((congrArg star k).trans (by rw [star_neg, st, neg_neg]))) h_loc_18215 z m
  exact (star_star _).symm.trans ((congrArg star this).trans e)
theorem analytic_matrix_condition_sup (c : Lie.complex_matrix_function_condition L) (t : PeriodUniformization F) : Lie.complex_matrix_function_condition (L ⊔ F) :=
  have := c.1
  have := t.1
  ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m =>
    ⟨map_mem_sup (fun z m => (c.2.2 σ z m).1) (fun z m => (t.2 z m σ).1) z m,
      characters_agree_on_sup (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2)
        (fun z m => (congrArg σ (t.2 z m σ).2).trans (t.2 _ (t.2 z m σ).1 σ).2.symm) z m⟩⟩

end finite_scale_index.finitary_prime_condition.AnalyticFieldExtensions_3
