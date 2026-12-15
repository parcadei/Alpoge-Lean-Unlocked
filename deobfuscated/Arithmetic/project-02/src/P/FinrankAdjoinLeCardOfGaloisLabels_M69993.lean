module
public import P.ExistsRescaledParameterBounds_M09545

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace has_bounded_polynomial_representation.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable (k F) in
def valuation_algebra_map : Submodule F (PadicComplexValuation k F → F) where
  carrier := {α | ∃ D, α ∈ period_map_absolute_value_bound D}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨D, a⟩ ⟨E, b⟩ => ⟨D ⊔ E, fun P => Valuation.map_add_le _
    ((a P).trans (WithZero.exp_le_exp.2 (le_sup_left (a := D) P)))
    ((b P).trans (WithZero.exp_le_exp.2 (le_sup_right (a := D) P)))⟩
  smul_mem' f α := fun ⟨D, a⟩ => by
    rcases eq_or_ne f 0 with rfl | h
    · exact ⟨0, by simp⟩
    · exact ⟨D - exists_monic_division_degree_bound k f, fun P => by
        simpa [P.valuation_eq_exp_neg_valuation_exponent h, local_order_eq_valuation_exponent, sub_eq_neg_add] using mul_le_mul_right (a P) (P.1 f)⟩

omit [IsAlgClosed k] [Mie_100 k F] in
theorem smul_mem_sum_bound {D E : Isr_100 k F} {f : F} {α} (hf : f ∈ galois_double_theta_translate D) (h : α ∈ period_map_absolute_value_bound E) : f • α ∈ period_map_absolute_value_bound (D + E) :=
  fun P => by simpa using mul_le_mul' (hf P) (h P)

omit [IsAlgClosed k] [Mie_100 k F] in
theorem relative_derivation_bound_mono {D E : Isr_100 k F} (h : D ≤ E) : period_map_absolute_value_bound D ≤ period_map_absolute_value_bound E :=
  fun _ a P => (a P).trans (WithZero.exp_le_exp.2 (h P))

theorem constant_mem_valuation_algebra (f : F) : (fun _ => f) ∈ valuation_algebra_map k F := by
  simpa [Pi.smul_def] using (valuation_algebra_map k F).smul_mem f (x := fun _ => 1) ⟨0, fun P => by simp⟩

def derivation_submodule (D : Isr_100 k F) : Submodule k (valuation_algebra_map k F) :=
  (period_map_absolute_value_bound D ⊔ LinearMap.range (LinearMap.pi fun _ => LinearMap.id)).comap
    ((valuation_algebra_map k F).subtype.restrictScalars k)

theorem mem_iff_sub_const_bounded {D : Isr_100 k F} {α : valuation_algebra_map k F} : α ∈ derivation_submodule D ↔ ∃ f : F, (α.1 - fun _ => f) ∈ period_map_absolute_value_bound D :=
  Submodule.mem_sup.trans ⟨fun ⟨_, a, _, ⟨f, b⟩, e⟩ => ⟨f, by
    rwa [show α.1 - (fun _ => f) = _ from sub_eq_of_eq_add (b ▸ e.symm)]⟩,
    fun ⟨f, h⟩ => ⟨_, h, _, ⟨f, rfl⟩, sub_add_cancel _ _⟩⟩

open Classical in
theorem residual_dimension_increment (D : Isr_100 k F) (P : PadicComplexValuation k F) : ∃ e, derivation_submodule (D + field_range_le_of_ratios_generate P) = derivation_submodule D ⊔ k ∙ e ∧
    lie_residual_commutes (D + field_range_le_of_ratios_generate P) = lie_residual_commutes D + (if e ∈ derivation_submodule D then 1 else 0) := by
  classical
  have wed_100 : P.1 (P.u ^ (-(D P + 1))) = WithZero.exp (D P + 1) := by
    rw [map_zpow₀, P.uniformizer_spec.1, ← WithZero.exp_zsmul]
    simp
  have he : Pi.single P (P.u ^ (-(D P + 1))) ∈ period_map_absolute_value_bound (D + field_range_le_of_ratios_generate P) := fun Q => by
    rcases eq_or_ne Q P with rfl | c
    · simp only [Pi.single_eq_same, wed_100]
      simp
    · simp [c]
  have sp : ∀ α ∈ period_map_absolute_value_bound (D + field_range_le_of_ratios_generate P), ∃ a : k, α - a • (Pi.single P (P.u ^ (-(D P + 1))) : PadicComplexValuation k F → F) ∈ period_map_absolute_value_bound D :=
    fun α h => ⟨P.ev (α P / P.u ^ (-(D P + 1))), fun Q => by
      rcases eq_or_ne Q P with rfl | c
      · have n : Q.u ^ (-(D Q + 1)) ≠ 0 := zpow_ne_zero _ Q.uniformizer_spec.2.2
        have := Q.from_spec_eval_of_is_affine_open (f := α Q / Q.u ^ (-(D Q + 1))) (by
          rw [map_div₀, wed_100, div_le_one₀ WithZero.exp_pos]
          simpa using h Q)
        rw [div_sub' n, map_div₀, wed_100, div_lt_one₀ WithZero.exp_pos, WithZero.exp_add, mul_comm (_ ^ _),
          ← Algebra.smul_def] at this
        simpa using (WithZero.lt_mul_exp_iff_le (by simp)).1 this
      · simpa [c, c.symm] using h Q⟩
  have le : D ≤ D + field_range_le_of_ratios_generate P := le_add_of_nonneg_right (by simp)
  refine ⟨⟨_, _, he⟩, le_antisymm (fun α h => ?_) (sup_le (Submodule.comap_mono
    (sup_le_sup_right (relative_derivation_bound_mono le) _)) ((Submodule.span_singleton_le_iff_mem _ _).2
      (mem_iff_sub_const_bounded.2 ⟨0, by simpa [← Pi.zero_def] using he⟩))), ?_⟩
  · obtain ⟨f, hf⟩ := mem_iff_sub_const_bounded.1 h
    obtain ⟨a, ha⟩ := sp _ hf
    rw [← sub_add_cancel α (a • ⟨_, _, he⟩)]
    exact Submodule.add_mem_sup (mem_iff_sub_const_bounded.2 ⟨f, by rwa [sub_right_comm] at ha⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have b := dimension_le_point_sub_dimension_add_one (D + field_range_le_of_ratios_generate P) P
  rw [add_sub_cancel_right] at b
  split_ifs with c
  · obtain ⟨f, hf⟩ := mem_iff_sub_const_bounded.1 c
    refine b.2.antisymm (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (theta_translate_mono le) fun e => ?_))
    have : (fun _ => f) ∈ period_map_absolute_value_bound D := e.ge (by simpa using sub_mem he (relative_derivation_bound_mono le hf) : (fun _ => f) ∈ period_map_absolute_value_bound (D + field_range_le_of_ratios_generate P))
    have := (by simpa using add_mem hf this : Pi.single P (P.u ^ (-(D P + 1))) ∈ period_map_absolute_value_bound D) P
    rw [Pi.single_eq_same, wed_100, WithZero.exp_le_exp] at this
    omega
  · refine (Submodule.finrank_mono fun f hf => ?_).antisymm b.1
    obtain ⟨a, ha⟩ := sp (fun _ => f) hf
    rcases eq_or_ne a 0 with rfl | a0
    · exact (by simpa using ha : (fun _ => f) ∈ period_map_absolute_value_bound D)
    · refine (c ((Submodule.smul_mem_iff _ a0).1 (mem_iff_sub_const_bounded.2 ⟨f, ?_⟩))).elim
      simpa using neg_mem ha

theorem derivation_submodule_eq_top {D : Isr_100 k F} (h : (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry k F = D.degree + 1) : derivation_submodule D = ⊤ := by
  have a : ∀ (l : Multiset (PadicComplexValuation k F)), 0 ≤ (l.map field_range_le_of_ratios_generate).sum ∧ derivation_submodule (D + (l.map field_range_le_of_ratios_generate).sum) = derivation_submodule D := fun l => by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons P l ih =>
      have p0 : (0 : Isr_100 k F) ≤ field_range_le_of_ratios_generate P := by simp
      rw [Multiset.map_cons, Multiset.sum_cons, add_comm (field_range_le_of_ratios_generate P), ← add_assoc]
      refine ⟨add_nonneg ih.1 p0, ?_⟩
      obtain ⟨e, e₁, e₂⟩ := residual_dimension_increment (D + (l.map field_range_le_of_ratios_generate).sum) P
      have b := riemann_roch_equality_mono (le_add_of_nonneg_right ih.1) h
      have c := riemann_roch_equality_mono ((le_add_of_nonneg_right ih.1).trans (le_add_of_nonneg_right p0)) h
      rw [map_add _ _ (field_range_le_of_ratios_generate P), Finsupp.degree_single, e₂] at c
      split_ifs at c with m
      · rw [e₁, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m), ih.2]
      · omega
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨E, hE⟩ := α.2
  have n : 0 ≤ D ⊔ E - D := sub_nonneg.2 le_sup_left
  obtain ⟨y, hy⟩ := exists_sum_single_of_degree n (Int.toNat_of_nonneg (Finset.sum_nonneg fun P _ => n P)).symm
  rw [← (a (Finset.univ.val.map y)).2, Multiset.map_map]
  refine mem_iff_sub_const_bounded.2 ⟨0, ?_⟩
  rw [show D + (Multiset.map (field_range_le_of_ratios_generate ∘ y) Finset.univ.val).sum = D ⊔ E from
    (congrArg _ hy.symm).trans (add_sub_cancel _ _)]
  simpa [← Pi.zero_def] using relative_derivation_bound_mono le_sup_right hE

theorem riemann_roch_dual_annihilator (D : Isr_100 k F) : FiniteDimensional k (derivation_submodule D).dualAnnihilator ∧
    (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry k F = D.degree + 1 + finrank k (derivation_submodule D).dualAnnihilator := by
  suffices h : FiniteDimensional k (valuation_algebra_map k F ⧸ derivation_submodule D) ∧
      (lie_residual_commutes D : ℤ) + prime_matrix_condition_of_siegel_geometry k F = D.degree + 1 + finrank k (valuation_algebra_map k F ⧸ derivation_submodule D) by
    have := h.1
    have e := (derivation_submodule D).dualQuotEquivDualAnnihilator
    exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Subspace.dual_finrank_eq, h.2]⟩
  obtain ⟨N, hN⟩ := genus_of_minpoly_criterion (k := k) (F := F)
  obtain ⟨P⟩ : Nonempty (PadicComplexValuation k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ D.degree + n := ⟨(N - D.degree).toNat, by omega⟩
  induction n generalizing D with
  | zero =>
    have := hN D (by simpa using hn)
    rw [derivation_submodule_eq_top this]
    exact ⟨inferInstance, by simp [this, finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (D + field_range_le_of_ratios_generate P) (by simp; omega)
    obtain ⟨e, e₁, e₂⟩ := residual_dimension_increment D P
    have q := Submodule.quotientQuotientEquivQuotientSup (derivation_submodule D) (k ∙ e)
    rw [e₁] at a b
    rw [Submodule.map_span, Set.image_singleton] at q
    have := q.symm.finiteDimensional
    have f := Module.Finite.of_submodule_quotient (k ∙ (derivation_submodule D).mkQ e)
    refine ⟨f, ?_⟩
    rw [← Submodule.finrank_quotient_add_finrank (k ∙ (derivation_submodule D).mkQ e), q.finrank_eq]
    rw [map_add, Finsupp.degree_single, e₂] at b
    split_ifs at b with m
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m, Submodule.span_zero_singleton,
        finrank_bot]
      omega
    · rw [Submodule.mkQ_apply, finrank_span_singleton (mt (Submodule.Quotient.mk_eq_zero _).1 m)]
      omega

def coordinate_relation_splitting (ω : Dual k (valuation_algebra_map k F)) : F →ₗ[k] Dual k (valuation_algebra_map k F) where
  toFun f := ω ∘ₗ DistribSMul.toLinearMap k _ f
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp

theorem coordinate_relation_eq_smul (ω : Dual k (valuation_algebra_map k F)) (f : F) (α) : coordinate_relation_splitting ω f α = ω (f • α) := rfl

theorem exists_vanishing_differential {ω : Dual k (valuation_algebra_map k F)} {D : Isr_100 k F} : ω ∈ (derivation_submodule D).dualAnnihilator ↔
    (∀ f, ω ⟨_, constant_mem_valuation_algebra f⟩ = 0) ∧ ∀ α : valuation_algebra_map k F, α.1 ∈ period_map_absolute_value_bound D → ω α = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h => ⟨fun f => h _ (mem_iff_sub_const_bounded.2 ⟨f, by simp⟩), fun α a =>
    h _ (mem_iff_sub_const_bounded.2 ⟨0, by simpa [← Pi.zero_def] using a⟩)⟩, fun h α a => ?_⟩
  obtain ⟨f, hf⟩ := mem_iff_sub_const_bounded.1 a
  simpa [h.1] using h.2 (α - ⟨_, constant_mem_valuation_algebra f⟩) hf

theorem coordinate_mem_dual_annihilator {ω : Dual k (valuation_algebra_map k F)} {D B : Isr_100 k F} (h : ω ∈ (derivation_submodule D).dualAnnihilator) {f : F}
    (hf : f ∈ galois_double_theta_translate B) : coordinate_relation_splitting ω f ∈ (derivation_submodule (D - B)).dualAnnihilator :=
  exists_vanishing_differential.2 ⟨fun g => (exists_vanishing_differential.1 h).1 (f * g), fun α a => (exists_vanishing_differential.1 h).2 _
    (by simpa using smul_mem_sum_bound hf a)⟩

theorem coordinate_relation_injective {ω : Dual k (valuation_algebra_map k F)} (h : ω ≠ 0) : Function.Injective (coordinate_relation_splitting ω) :=
  (injective_iff_map_eq_zero _).2 fun f e => by_contra fun c => h (LinearMap.ext fun α => by
    simpa [coordinate_relation_eq_smul, c] using LinearMap.congr_fun e (f⁻¹ • α))

theorem exists_scalar_of_mem_annihilator {ω ω' : Dual k (valuation_algebra_map k F)} {D : Isr_100 k F} (h : ω ∈ (derivation_submodule D).dualAnnihilator)
    (h' : ω' ∈ (derivation_submodule D).dualAnnihilator) (h₀ : ω ≠ 0) : ∃ f, coordinate_relation_splitting ω f = ω' := by
  obtain ⟨P⟩ : Nonempty (PadicComplexValuation k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = |D.degree| + 3 * prime_matrix_condition_of_siegel_geometry k F + 1 := ⟨_, rfl⟩
  let B := Finsupp.single P n
  let L := ((coordinate_relation_splitting ω ∘ₗ (galois_double_theta_translate B).subtype).coprod (coordinate_relation_splitting ω' ∘ₗ (galois_double_theta_translate B).subtype)).codRestrict
    (derivation_submodule (D - B)).dualAnnihilator fun x => add_mem (coordinate_mem_dual_annihilator h x.1.2) (coordinate_mem_dual_annihilator h' x.2.2)
  obtain ⟨_, a⟩ := riemann_roch_dual_annihilator (D - B)
  have b := local_section_differential B
  have d := le_abs_self D.degree
  have d' := neg_abs_le D.degree
  rw [lie_residual_commutes, space_eq_bot_of_negative_degree (by simp [B]; omega), finrank_bot] at a
  obtain ⟨x, x₁, x₂⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod]
    simp [B, lie_residual_commutes] at a b ⊢
    omega))
  replace x₁ : coordinate_relation_splitting ω x.1 + coordinate_relation_splitting ω' x.2 = 0 := congrArg Subtype.val x₁
  have symmetric_shear_conjugation : x.2.1 ≠ 0 := fun z => x₂ (Prod.ext (Subtype.ext (coordinate_relation_injective h₀ (by simpa [z] using x₁)))
    (Subtype.ext z))
  refine ⟨-(x.1 / x.2), LinearMap.ext fun α => ?_⟩
  have := LinearMap.congr_fun x₁ (x.2.1⁻¹ • α)
  simp only [LinearMap.add_apply, coordinate_relation_eq_smul, smul_inv_smul₀ symmetric_shear_conjugation, smul_smul, LinearMap.zero_apply] at this
  rw [coordinate_relation_eq_smul, neg_smul, map_neg, div_eq_mul_inv, neg_eq_of_add_eq_zero_right this]

theorem exists_prescribed_valuation_values : ∃ (ω : (PadicComplexValuation k F → F) →ₗ[k] k) (W : Isr_100 k F), DerivationAnnihilator ω W := by
  classical
  obtain ⟨P⟩ : Nonempty (PadicComplexValuation k F) := inferInstance
  obtain ⟨_, a⟩ := riemann_roch_dual_annihilator (Finsupp.single P (-2) : Isr_100 k F)
  rw [lie_residual_commutes, space_eq_bot_of_negative_degree (by simp), finrank_bot, Finsupp.degree_single] at a
  obtain ⟨ω, w₁, w₂⟩ := (Submodule.ne_bot_iff (derivation_submodule (Finsupp.single P (-2))).dualAnnihilator).1
    fun e => by
      rw [e, finrank_bot] at a
      omega
  obtain ⟨N, hN⟩ := genus_of_minpoly_criterion (k := k) (F := F)
  obtain ⟨_, ⟨W, hW, rfl⟩, homogeneous_relation_matrix⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ D : Isr_100 k F, ω ∈ (derivation_submodule D).dualAnnihilator ∧ D.degree = n)
    ⟨N, by
      rintro _ ⟨D, h, rfl⟩
      by_contra c
      rw [derivation_submodule_eq_top (hN D (by omega)), Submodule.dualAnnihilator_top] at h
      exact w₂ h⟩ ⟨_, _, w₁, rfl⟩
  obtain ⟨ω', e⟩ := LinearMap.exists_extend (p := (valuation_algebra_map k F).restrictScalars k) ω
  have e' : ∀ α : valuation_algebra_map k F, ω' α = ω α := LinearMap.congr_fun e
  refine ⟨ω', W, fun f => (e' ⟨_, constant_mem_valuation_algebra f⟩).trans ((exists_vanishing_differential.1 hW).1 f), fun D => ⟨fun h => ?_,
    fun h α a => (e' ⟨α, _, a⟩).trans ((exists_vanishing_differential.1 hW).2 _ (relative_derivation_bound_mono h a))⟩⟩
  refine le_sup_left.trans (eq_of_le_of_degree_le le_sup_right (homogeneous_relation_matrix _ ⟨_, exists_vanishing_differential.2 ⟨(exists_vanishing_differential.1 hW).1,
    fun α a => ?_⟩, rfl⟩)).ge
  have b : (fun Q => if W Q ≤ D Q then α.1 Q else 0) ∈ period_map_absolute_value_bound D := fun Q => by
    by_cases c : W Q ≤ D Q
    · simpa [c] using a Q
    · simp [c]
  have := (exists_vanishing_differential.1 hW).2 (α - ⟨_, _, b⟩) fun Q => by
    by_cases c : W Q ≤ D Q
    · simp [c]
    · simpa [c, (not_le.1 c).le] using a Q
  rwa [map_sub, ← e' ⟨_, _, b⟩, h _ b, sub_zero] at this

theorem DerivationAnnihilator.iff_exists_bounded_block_data {ω : (PadicComplexValuation k F → F) →ₗ[k] k} {W : Isr_100 k F} (h : DerivationAnnihilator ω W) : LevelIndexedCoordinateFamily W := fun D => by
  let ω' : Dual k (valuation_algebra_map k F) := ω ∘ₗ (valuation_algebra_map k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (derivation_submodule E).dualAnnihilator ↔ E ≤ W := fun E => exists_vanishing_differential.trans
    ((and_iff_right h.const).trans (Iff.trans ⟨fun a α b => a ⟨α, _, b⟩ b, fun a α => a α⟩ (h.kill E)))
  obtain ⟨P⟩ : Nonempty (PadicComplexValuation k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + field_range_le_of_ratios_generate P)).1 (z ▸ zero_mem _) P
  rw [(riemann_roch_dual_annihilator D).2, lie_residual_commutes, (Submodule.equivMapOfInjective _ (coordinate_relation_injective n) _).finrank_eq]
  refine congrArg (fun U : Submodule k _ => D.degree + 1 + (finrank k U : ℤ))
    (le_antisymm (fun η a => ?_) ?_)
  · obtain ⟨f, rfl⟩ := exists_scalar_of_mem_annihilator ((m _).2 inf_le_right) (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (relative_derivation_bound_mono (inf_le_left (a := D))) _)) a) n
    refine Submodule.mem_map_of_mem ?_
    rcases eq_or_ne f 0 with rfl | pair_eq_code_of_equality
    · exact zero_mem _
    have := coordinate_mem_dual_annihilator a ((mem_divisor_space_iff_1 (D := exists_monic_division_degree_bound k f) (inv_ne_zero pair_eq_code_of_equality)).2 (by
      rw [← deriv_mul_eventually (inv_ne_zero pair_eq_code_of_equality) pair_eq_code_of_equality, inv_mul_cancel₀ pair_eq_code_of_equality, degree_eq_zero_iff_constant.2 ⟨1, map_one _⟩]))
    rw [show coordinate_relation_splitting (coordinate_relation_splitting ω' f) f⁻¹ = ω' from LinearMap.ext fun α => by simp [coordinate_relation_eq_smul, pair_eq_code_of_equality], m] at this
    rw [mem_divisor_space_iff_1 pair_eq_code_of_equality, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  · rintro _ ⟨f, hf, rfl⟩
    simpa using coordinate_mem_dual_annihilator ((m W).2 le_rfl) hf

theorem LevelIndexedCoordinateFamily.finrank_adjoin_le_card_of_galois_labels {W : Isr_100 k F} (h : LevelIndexedCoordinateFamily W) :
    W.degree = 2 * (prime_matrix_condition_of_siegel_geometry k F : ℤ) - 2 ∧ lie_residual_commutes W = prime_matrix_condition_of_siegel_geometry k F := by
  have a := h 0
  have b := h W
  rw [sub_zero, lie_residual_zero_eq_one, map_zero] at a
  rw [sub_self, lie_residual_zero_eq_one] at b
  omega

end has_bounded_polynomial_representation.V

end
