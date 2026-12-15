import P.ProjectiveGeneratorsTrdegBound_M34195
import P.ExistsResidueSpecialization_M35742
import P.ExistsComplementaryRankMinor_M08780
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.dedekind_integrality_condition_5
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound Subring LocalEvaluationField
section
variable {F : Type} [Field F] {S T Q : Subring F} {a : F} (δ : Derivation ℤ F F)
def RationalBoxApproximation (Q : Subring F) : Subring F where
  carrier := {a | a ∈ Q ∧ δ a ∈ Q}
  mul_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨mul_mem a c, by rw [δ.leibniz]; exact add_mem (mul_mem a d) (mul_mem c b)⟩
  one_mem' := ⟨one_mem _, by simp⟩
  add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨add_mem a c, by rw [map_add]; exact add_mem b d⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  neg_mem' := fun ⟨a, b⟩ => ⟨neg_mem a, by rw [map_neg]; exact neg_mem b⟩
def bounded_linear_family : Subfield F where
  carrier := {a | δ a = 0}
  mul_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  one_mem' := δ.map_one_eq_zero
  add_mem' := fun (a : δ _ = 0) (b : δ _ = 0) => by simp [a, b]
  zero_mem' := map_zero δ
  neg_mem' := fun (a : δ _ = 0) => by simp [a]
  inv_mem' := fun _ (a : δ _ = 0) => (δ.leibniz_inv _).trans (by rw [a, smul_zero])
def conjugate_derivation_5 (e : F ≃+* F) : Derivation ℤ F F := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun a => e (δ (e.symm a))) (by simp)))
  fun a b => show e (δ (e.symm _)) = a * e (δ (e.symm b)) + b * e (δ (e.symm a)) by simp
variable {δ}
theorem projection_mul_inverse_mul_projection (h : a ∈ RationalBoxApproximation δ Q) (i : a⁻¹ ∈ Q) : a⁻¹ ∈ RationalBoxApproximation δ Q :=
  ⟨i, by rw [δ.leibniz_inv]; exact mul_mem (neg_mem (pow_mem i 2)) h.2⟩
theorem derivation_mem_of_etale (l : S ≤ T) (e : (inclusion l).Etale) (h : ∀ s ∈ S, δ s ∈ T) (m : a ∈ T) : δ a ∈ T := by
  letI := (inclusion l).toAlgebra
  haveI : Algebra.Etale S T := RingHom.etale_algebraMap.1 e
  haveI : IsScalarTower S T F := .of_algebraMap_eq fun _ => rfl
  let d : Derivation S T (F ⧸ (1 : Submodule T F)) := .mk' ⟨⟨fun a => Submodule.Quotient.mk (δ a),
    fun a b => congrArg Submodule.Quotient.mk (δ.map_add a b)⟩, fun c x => (Submodule.Quotient.eq _).2
      (Submodule.mem_one.2 ⟨x * ⟨_, h c c.2⟩, eq_sub_of_add_eq' (δ.leibniz c x).symm⟩)⟩
    fun a b => congrArg Submodule.Quotient.mk (δ.leibniz a b)
  obtain ⟨b, k⟩ := Submodule.mem_one.1 ((Submodule.Quotient.mk_eq_zero _).1 ((d.liftKaehlerDifferential_comp_D ⟨a, m⟩).symm.trans
    (by rw [Subsingleton.elim (KaehlerDifferential.D S T _) 0, map_zero])))
  exact (show b.1 = δ a from k) ▸ b.2
variable [CharZero F]
theorem integral_mem_bounded_family (l : S ≤ (bounded_linear_family δ).toSubring) (i : IsIntegral S a) : a ∈ bounded_linear_family δ := by
  replace i : IsIntegral (bounded_linear_family δ) a := is_integral_of_subalgebra_inclusion l i
  let d : Derivation (bounded_linear_family δ) F F := .mk' ⟨δ.toLinearMap.toAddHom, fun c x => (δ.leibniz c.1 x).trans (by
    rw [show δ c.1 = 0 from c.2, smul_zero, add_zero]; rfl)⟩ δ.leibniz
  have := d.map_aeval (minpoly (bounded_linear_family δ) a) a
  rw [minpoly.aeval, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))
theorem specialization_subring_le_bounded_family [Algebra Alg_100 F] {O} : algebraic_relation_of_cofinite_specializations F O ≤ (bounded_linear_family δ).toSubring := weighted_sum_bound_1 fun c _ => integral_mem_bounded_family le_rfl
  (((algebraicClosure.isAlgebraic ℚ ℂ).1 c).isIntegral.map_of_comp_eq (Rat.castHom (bounded_linear_family δ)) (algebraMap Alg_100 F) (RingHom.ext_rat _ _))
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {a : W.F} {S : Subring W.F} {O : Subring ℂ} {M d : ℕ}
  {α β : transform_compatible D.n ℚ} {j j' : Fin W.n} {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {b : Fin s.m} {δ : Derivation ℤ W.F W.F}
theorem integer_image_mem_action (a : 𝓞 K) : W.κ a ∈ W.action_mem_iff S := a.isIntegral.map_of_comp_eq (Int.castRingHom S) W.κ (RingHom.ext_int _ _)
theorem dependent_pair_germ_bound : ∀ a ∈ S ⊔ algebraic_relation_of_cofinite_specializations W.F O, W.π α a ∈ W.pS α S ⊔ algebraic_relation_of_cofinite_specializations W.F O :=
  sup_le (c := comap (W.π α : W.F →+* W.F) (W.pS α S ⊔ algebraic_relation_of_cofinite_specializations W.F O))
    (fun a m => (le_sup_left : _ ≤ W.pS α S ⊔ algebraic_relation_of_cofinite_specializations W.F O) (mem_projection_iff.2 ⟨a, m, rfl⟩))
    (weighted_sum_bound_1 fun c m => (le_sup_right : _ ≤ W.pS α S ⊔ algebraic_relation_of_cofinite_specializations W.F O) (mem_top_specializations_iff.2 ⟨c, m, ((W.π α).commutes c).symm⟩))
variable (W j j' α O d) in
abbrev Qq : Subring W.F := W.Ari_100 (3 * d ^ 2) ⊓ W.action_mem_iff (W.S j ⊔ W.pS α (W.S j') ⊔ algebraic_relation_of_cofinite_specializations W.F O)
variable (W j j' α) in
def coordinate_relation_set : transform_compatible s.m W.F := of fun i c => W.π α (W.d j' c ((W.π α).symm ((W.P j).t i)))
variable (A : W.LocalArithmeticCompatibility H N)
include A
theorem matrix_lift_unique (m : 3 ∣ M) : W.S j ⊔ W.B O M (W.i j) = W.Ari_100 M ⊓ W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F O) := by
  refine le_antisymm (sup_le (le_inf (A.le_arithmetic_family_of_three_dvd m) (le_sup_left.trans le_valuation_closure)) (inf_le_inf_left _ (valuation_space_mono A.algebraic_relation_of_specializations))) fun a u => ?_
  have h1 : W.h (W.i j) j 1 ∈ W.action_mem_iff (W.Z O (W.i j)) := eval_mem_of_sup_inf_closed integer_image_mem_action (fun l => le_valuation_closure (coordinate_mem_chart l)) _
  have n0 : (N : W.F) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have h0 := (A.gen j).2.1
  have g1 := mul_mem (natCast_mem _ N) h1
  have g2 := A.le_arithmetic_family_of_three_dvd m (mul_mem (natCast_mem _ N) (A.single_mem_weight_space_1 (j := j) j))
  obtain ⟨n, k⟩ := action_le_localization g1 (sup_le (A.generated_subring_le_iff.2 ⟨⟨fun a => le_extension_of_mem _ (integer_image_mem_action a), fun l => le_extension_of_mem _ (le_valuation_closure (coordinate_mem_chart l))⟩,
    ⟨1, by rwa [pow_one, mul_right_comm, mul_inv_cancel₀ n0, one_mul]⟩, ⟨1, by
      rw [pow_one, mul_inv_cancel_right₀ h0]; exact natCast_mem _ N⟩⟩) ((le_sup_left.trans le_valuation_closure).trans (le_extension_of_mem _))) u.2
  exact localize_at_element_le (S := W.B O M (W.i j)) ⟨g2, g1⟩ (mul_ne_zero n0 h0) le_sup_right (le_sup_left (a := W.S j) (by
    rw [mul_inv]; exact mul_mem (A.generated_subring_le_iff.1 le_rfl).2.1 (A.generated_subring_le_iff.1 le_rfl).2.2)) ⟨n, mul_mem (pow_mem g2 n) u.1, k⟩
theorem weighted_characteristic_integral (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.exists_unique_adic_variable_lift j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2
theorem trace_span_of_paired_scalars (e : W.SplitInvariantFrame O M) (m : a ∈ W.S j ⊔ W.B O M (W.i j)) : W.d j b a ∈ W.S j ⊔ W.B O M (W.i j) :=
  let ⟨l, e, _⟩ := e j
  derivation_mem_of_etale l e (fun _ k => (sup_le (c := RationalBoxApproximation (W.d j b) _) (fun _ m => ⟨l (le_sup_left (a := W.S j) m), le_sup_left (a := W.S j) (weighted_characteristic_integral A m)⟩)
    (fun x m => ⟨l (le_sup_right (a := W.S j) m), (show W.d j b x = 0 from specialization_subring_le_bounded_family m).symm ▸ zero_mem _⟩) k).2) m
theorem differential_mem_sup (m : a ∈ W.S j ⊔ W.S j') : W.d j b a ∈ W.S j ⊔ W.S j' := derivation_mem_of_etale le_sup_left
  (etale_inclusion_of_localization _ (A.det_pair_ne_zero orbit_approximation_even_scale (A.ne_zero_of_order_eq_one j)) (A.sup_eq_localization le_rfl j') _) (fun _ k => le_sup_left (a := W.S j) (weighted_characteristic_integral A k)) m
variable (h : WeightedPullbackData D D d α)
include h
theorem reduction_parameter_top : W.reduction_parameter_condition ⊤ d := ⟨A.exists_polynomial_split_frame _ ⟨by have := h.1; positivity, dvd_mul_right _ _⟩, fun α k i l => (A.val d α k i l).1⟩
theorem conjugate_diagonal_quadratic_le : W.S j ≤ Qq W O d α j j' ∧ W.pS α (W.S j') ≤ Qq W O d α j j' :=
  ⟨le_inf (A.le_arithmetic_family_of_three_dvd (dvd_mul_right _ _)) ((le_sup_left.trans le_sup_left).trans le_valuation_closure),
    le_inf (fun _ ⟨_, m, e⟩ => e ▸ A.action_mem_scaled_family h (A.le_arithmetic_family_of_three_dvd dvd_rfl m)) ((le_sup_right.trans le_sup_left).trans le_valuation_closure)⟩
section
variable (o : W.reduction_parameter_condition O d)
include o
theorem adjoin_generator_comparison (l) : W.ζ 1 l / W.ζ α (W.i j') ∈ W.action_mem_iff (W.pS α (W.S j') ⊔ algebraic_relation_of_cofinite_specializations W.F O) := by
  rw [← inv_mul_of_weighted_pullback h, ← (A.automorphy_factor_action _ _ _ _ h (exists_left_inverse_pullback h)).1]
  exact map_mem_closure_1 (W.π α : W.F →+* W.F) (fun x m => le_valuation_closure (dependent_pair_germ_bound x (A.algebraic_relation_of_specializations m))) (o.2 _ (exists_left_inverse_pullback h) _ l)
theorem inv_mem_local_set : (W.h (W.i j) j' α)⁻¹ ∈ Qq W O d α j j' := ⟨inv_mem_arithmetic_family (A.pullback_ratio_mem_arithmetic_family h), valuation_space_mono (sup_le_sup_right le_sup_right _) (by
  obtain ⟨e, k⟩ := A.coefficient_eq_zeta_ratio_pow_mul_action h (W.i j) j'
  rw [k, mul_inv, ← inv_pow, inv_div, ← map_inv₀]
  exact mul_mem (pow_mem (adjoin_generator_comparison A h o _) e) (le_valuation_closure (le_sup_left (a := W.pS α _) ⟨_, (A.generated_subring_le_iff.1 le_rfl).2.2, rfl⟩)))⟩
theorem local_ideal_le_localization : ∃ m, Qq W O d α j j' ≤ localize_at_element (W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)) (W.h (W.i j) j' α) m := by
  have w : ∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F O) := fun l => valuation_space_mono A.algebraic_relation_of_specializations (o.2 α h _ l)
  have m : W.h (W.i j) j' α ∈ _ := eval_mem_of_sup_inf_closed integer_image_mem_action w _
  have s1 := (le_sup_left.trans le_valuation_closure).trans (le_extension_of_mem m)
  rw [matrix_lift_unique A (dvd_mul_right _ _)]
  exact ⟨⟨A.pullback_ratio_mem_arithmetic_family h, m⟩, fun a u => (action_le_localization m (sup_le (sup_le s1 (A.pullback_subring_le h (A.ne_zero_of_order_eq_one j) (fun a => s1 (A.residue_mem_subring a))
    (s1 (A.generated_subring_le_iff.1 le_rfl).2.1) (fun l => le_extension_of_mem _ (w l)) (inv_mem_localization _))) ((le_sup_right.trans le_valuation_closure).trans (le_extension_of_mem m))) u.2).imp
      fun n k => ⟨mul_mem (pow_mem (A.pullback_ratio_mem_arithmetic_family h) n) u.1, k⟩⟩
theorem derivation_mem_local_ideal (u : a ∈ Qq W O d α j j') : W.d j b a ∈ Qq W O d α j j' := by
  obtain ⟨m, k⟩ := local_ideal_le_localization A h o (j := j) (j' := j')
  have l : W.S j ⊔ W.B O (3 * d ^ 2) (W.i j) ≤ Qq W O d α j j' := (matrix_lift_unique A (dvd_mul_right _ _)).le.trans
    (inf_le_inf_left _ (valuation_space_mono (sup_le_sup_right le_sup_left _)))
  have l' : _ ≤ RationalBoxApproximation (W.d j b) _ := fun _ m => ⟨l m, l (trace_span_of_paired_scalars A o.1 m)⟩
  exact (localize_at_element_le m (A.det_pair_ne_zero h (A.ne_zero_of_order_eq_one j)) l' (projection_mul_inverse_mul_projection (l' m) (inv_mem_local_set A h o)) (k u)).2
end
theorem coefficient_subring_le (l : W.S j ≤ (bounded_linear_family δ).toSubring) : Qq W ⊤ d α j j' ≤ (bounded_linear_family δ).toSubring := by
  obtain ⟨m, k⟩ := local_ideal_le_localization A h (reduction_parameter_top A h) (j := j) (j' := j')
  have l' := (matrix_lift_unique A (dvd_mul_right 3 (d ^ 2))).le.trans fun _ u => integral_mem_bounded_family (sup_le l (specialization_subring_le_bounded_family (O := ⊤))) u.2
  exact k.trans (localize_at_element_le m (A.det_pair_ne_zero h (A.ne_zero_of_order_eq_one j)) l' ((bounded_linear_family δ).inv_mem (l' m)))
theorem exists_section_derivative_matrix : (of fun b i => W.d j i (W.π α ((W.P j').t b))) * coordinate_relation_set W α j j' = 1 := mul_eq_one_comm.1 (Matrix.ext fun c i => by
  obtain ⟨δ, e⟩ : ∃ δ : Derivation ℤ W.F W.F, ∀ a, δ a = W.d j i a - ∑ b, W.d j i (W.π α ((W.P j').t b)) *
      W.π α (W.d j' b ((W.π α).symm a)) := ⟨W.d j i - ∑ b, W.d j i (W.π α ((W.P j').t b)) • conjugate_derivation_5 (W.d j' b) (W.π α).toRingEquiv,
    fun a => congrArg (_ - ·) (valuation_matrix_subring.P.derivative_transformed_section _ _ a)⟩
  have k : ∀ l, W.ζ 1 l / W.ζ α (W.i j') ∈ bounded_linear_family δ := fun l => integral_mem_bounded_family (sup_le (by
    rintro _ ⟨x, m, rfl⟩
    refine (e _).trans (sub_eq_zero.2 ((((A.hk j j' d α h).1.ext i).2 ⟨x, m⟩).trans (Finset.sum_congr rfl fun b _ =>
      congrArg (_ * W.π α ·) (((A.exists_unique_adic_variable_lift j').2.2.2.1 b _).trans (congrArg _ ((W.π α).symm_apply_apply x).symm)))))) specialization_subring_le_bounded_family)
    (adjoin_generator_comparison A h (reduction_parameter_top A h) l)
  have shifted_commutator_sandwich_eq_zero : ∀ a, W.κ a ∈ (bounded_linear_family δ).toSubring := fun a => specialization_subring_le_bounded_family (A.integer_image_mem_valuation_ring ⊤ a)
  have mul_106 : ∀ l, W.f (W.i j) l ∈ (bounded_linear_family δ).toSubring := fun l =>
    (div_div_div_cancel_right₀ (A.pullback_weight_ne_zero h (A.ne_zero_of_order_eq_one j')) _ _ ▸ div_mem (k l) (k (W.i j)) : _ / _ ∈ bounded_linear_family δ)
  have : δ _ = 0 := A.generated_subring_le_iff.2 ⟨⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, (bounded_linear_family δ).inv_mem (natCast_mem _ N), (bounded_linear_family δ).inv_mem (eval_mem_of_sup_inf_closed shifted_commutator_sandwich_eq_zero mul_106 _)⟩ ((W.P j).t c).2
  rw [e, sub_eq_zero, ← (A.exists_unique_adic_variable_lift j).2.2.2.1, ((A.exists_unique_adic_variable_lift j).2.1.dt i c).1] at this
  rw [Matrix.mul_apply, one_apply, Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  exact this.symm.trans ((em (i = c)).elim (fun z => by simp [z]) fun z => by simp [z, show ¬c = i from Ne.symm z]))
variable (int : valuation_matrix_subring.intermediate_field_valuation_bound_6)
include int
theorem derivation_variable_mem_supported (l : W.S j ≤ S) (l' : W.pS α (W.S j') ≤ S) (t : ∀ b, ∀ a ∈ S, W.d j b a ∈ S) (J : ∀ a b, coordinate_relation_set W α j j' a b ∈ S) (a b) :
    (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S := ((int _ _ _ _ _ _ _ _ _ _ _ _ (A.exists_unique_adic_variable_lift j).2.1 (A.exists_unique_adic_variable_lift j').2.1 (A.hk j j' d α h).1
  (exists_section_derivative_matrix A h)).2 S (fun _ ⟨x, e⟩ => e ▸ l x.2) (fun _ ⟨x, e⟩ => l' ⟨x, x.2, e⟩) t J a b).symm
theorem inverse_and_matrix_entries_mem (o : W.reduction_parameter_condition O d) : ∀ a b, (W.c j j' α)⁻¹ a b ∈ Qq W O d α j j' ∧ W.c j j' α a b ∈ Qq W O d α j j' :=
  derivation_variable_mem_supported A h int (conjugate_diagonal_quadratic_le A h).1 (conjugate_diagonal_quadratic_le A h).2 (fun _ _ => derivation_mem_local_ideal A h o) fun a b => ⟨mem_arithmetic_family_iff.2 fun γ m => by
    have := congrArg (·.map (W.π (pairing_condition_of_abs_det_le γ.1))) (exists_section_derivative_matrix A h (j := j) (j' := j'))
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    rw [show (of fun b i => W.d j i (W.π α ((W.P j').t b))).map (W.π (pairing_condition_of_abs_det_le γ.1)) = of fun b i => W.d j i (W.π α ((W.P j').t b)) from
      Matrix.ext fun b i =>
      mem_arithmetic_family_iff.1 (derivation_mem_local_ideal A h o ((conjugate_diagonal_quadratic_le A h).2 ⟨_, ((W.P j').t b).2, rfl⟩)).1 γ m] at this
    exact Matrix.ext_iff.2 (left_inv_eq_right_inv (mul_eq_one_comm.1 this) (exists_section_derivative_matrix A h)) a b,
  by
    have l : W.pS α (W.S j' ⊔ W.pS α⁻¹ (W.S j)) ≤ W.S j ⊔ W.pS α (W.S j') := map_le_iff_le_comap.2 (sup_le
      (fun x m => (le_sup_right : _ ≤ W.S j ⊔ W.pS α (W.S j')) (mem_projection_iff.2 ⟨x, m, rfl⟩)) (by
        rintro _ ⟨x, m, rfl⟩
        exact (le_sup_left : _ ≤ W.S j ⊔ W.pS α (W.S j')) (show W.π α (W.π α⁻¹ x) ∈ W.S j from (A.representation_inv_apply h x).symm ▸ m)))
    exact map_mem_closure_1 (W.π α : W.F →+* W.F) (fun x m => le_valuation_closure (sup_le_sup_right l _ (dependent_pair_germ_bound x m))) (derivation_mem_local_ideal A (exists_left_inverse_pullback h) o
      ((conjugate_diagonal_quadratic_le A (exists_left_inverse_pullback h)).2 (mem_projection_iff.2 ⟨_, ((W.P j).t a).2, (W.π α).eq_symm_apply.2 (A.representation_inv_apply h _)⟩))).2⟩
omit A h

theorem derivation_frame_base_change : independent_multiples_small_span_bound := fun D C s K W l H N A j j' => by
  refine ⟨fun b a u => ?_, fun γ m => ?_, fun d α h => ⟨reduction_parameter_top A h, fun O o => ⟨inverse_and_matrix_entries_mem A h int o, A.det_pair_ne_zero h (A.ne_zero_of_order_eq_one j), inv_mem_local_set A h o,
    (conjugate_diagonal_quadratic_le A h).2, fun a u => (local_ideal_le_localization A h o).elim fun m k => (k u).imp fun n k => by
      rw [pow_succ' (W.h _ _ _) n, mul_assoc]; exact mul_mem m k⟩⟩⟩
  · obtain ⟨M, m, k⟩ := A.field_tower_polynomial_criterion a
    exact ((matrix_lift_unique A m.2).le (trace_span_of_paired_scalars A (A.exists_polynomial_split_frame M m) ((matrix_lift_unique A m.2).ge ⟨k, u⟩))).2
  have f : ∀ a ∈ W.S j' ⊔ W.S j, W.π (pairing_condition_of_abs_det_le γ.1) a = a := fun a u => mem_arithmetic_family_iff.1 (sup_le (A.le_arithmetic_family_of_three_dvd dvd_rfl) (A.le_arithmetic_family_of_three_dvd dvd_rfl) u) γ m
  refine derivation_variable_mem_supported A (exists_intertwining_congruence_element m) int le_sup_left (fun _ ⟨x, u, e⟩ => le_sup_right (a := W.S j) ((e.symm.trans (A.level_action_eq_self m u)).symm ▸ u))
    (fun _ _ => differential_mem_sup A) fun a b => ?_
  have := differential_mem_sup A (b := b) (le_sup_right (a := W.S j') ((W.P j).t a).2)
  rw [coordinate_relation_set, of_apply, (W.π _).symm_apply_eq.2 (A.level_action_eq_self m ((W.P j).t a).2).symm, f _ this, sup_comm]
  exact this
omit int
theorem agree_on_generated_set (A : W.LocalArithmeticCompatibility H N) {σ u Ψ} (f : bou_100 K σ) (t : W.AdmissibleSubobjectAction σ u Ψ) {e e' : W.F →+* W.F} (k : ∀ a, e (W.κ a) = W.κ a)
    (k' : ∀ a, e' (W.κ a) = W.κ a) (q : ∀ l, Ψ (e (W.f (W.i j) l)) = e' (W.f (W.i j) l)) : ∀ a ∈ W.S j, Ψ (e a) = e' a := by
  have shifted_commutator_sandwich_eq_zero : ∀ a, W.κ a ∈ ((Ψ.toRingHom.comp e).eqLocusField e').toSubring := fun a => by
    obtain ⟨c, p, -, r⟩ := A.exists_integral_lift_of_integer a
    show Ψ (e _) = _
    rw [k, k', r]
    exact t.cs c c (p ▸ (f _ (a : K).2).symm)
  exact A.generated_subring_le_iff.2 ⟨⟨shifted_commutator_sandwich_eq_zero, q⟩, Subfield.inv_mem _ (natCast_mem _ N), Subfield.inv_mem _ (eval_mem_of_sup_inf_closed shifted_commutator_sandwich_eq_zero q _)⟩
theorem integral_matrix_hypotheses_of_galois (A : W.LocalArithmeticCompatibility H N) {σ u Ψ y y' z} (t : W.AdmissibleSubobjectAction σ u Ψ) (m : C.GaloisLevelCompatibility σ y y' u) (e : W.IntegralMatrixHypotheses y a z) : W.IntegralMatrixHypotheses y' (Ψ a) (σ z) :=
  let ⟨M, k, v⟩ := A.field_tower_polynomial_criterion a; (t.lv M k a).2 v y y' u z m conjugate_period_lattice_refl e
theorem level_le_of_galois_compatibility (A : W.LocalArithmeticCompatibility H N) {σ u y y'} (f : bou_100 K σ) (m : C.GaloisLevelCompatibility σ y y' u) (l : W.S j ≤ W.L y) : W.S j ≤ W.L y' := fun a k => by
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have := (integral_matrix_hypotheses_of_galois (a := a) A t m (eval_eq_residue_of_close (C.wf _ _ _ _ m).1 ⟨a, l k⟩)).pow_mul_mem_of_span_mul_le
  rwa [show Ψ a = a from agree_on_generated_set A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _) a k] at this
theorem matrix_right_cancel_frame (A : W.LocalArithmeticCompatibility H N) {y} (m : y ∈ D.X) (l : W.S j ≤ W.L y) {g g' : transform_compatible s.N ℂ} (e : g * W.E j y = g' * W.E j y) : g = g' := by
  obtain ⟨⟨k, a⟩, b, -⟩ := A.fr j y _ (specialize_of_kernel_inclusion m l)
  have : LinearMap.range (W.E j y).mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (((rank_mul_eq_right_of_isUnit_det k _
    ((isUnit_iff_isUnit_det k).1 a.1.1)).symm.trans (b k a).1.1).trans (Module.finrank_fin_fun ℂ).symm)
  refine mulVec_injective (funext fun v => ?_)
  obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 this v
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, e]
theorem commute_conj_iff (int : valuation_matrix_subring.intermediate_field_valuation_bound_6) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) : finite_place_condition_6 := fun D C s K W l H N A j j' σ d α β y y' u u' f h m m' transcendence_basis_specialization_step => by
  obtain ⟨β', h', k, -⟩ := (eventually_analytic_orbit_relation D C σ d α y y' u h m).1 _ _ m'
  obtain rfl := ((eventually_analytic_orbit_relation D C σ d α y y' u h m).2.1 _ _ _ _ m' transcendence_basis_specialization_step).1 _ k
  obtain ⟨Ψ, t⟩ := A.act σ y y' u f m
  have z := t.hk d α β' _ _ _ h h' m' transcendence_basis_specialization_step
  have s1 : ∀ a ∈ W.S j, Ψ a = a := agree_on_generated_set A f t (e := .id _) (e' := .id _) (fun _ => rfl) (fun _ => rfl) (t.fx _)
  have s2 : ∀ a ∈ W.S j', Ψ (W.π α a) = W.π β' a := agree_on_generated_set A f t (e := W.π α) (e' := W.π β') A.projection_fixes_integers A.projection_fixes_integers fun l => by
    show Ψ (W.π α _) = W.π β' _
    rw [A.pullback_ratio h, A.pullback_ratio h', ← div_div_div_cancel_right₀ (A.ne_zero_of_order_eq_one j), map_div₀, z, z, div_div_div_cancel_right₀ (A.ne_zero_of_order_eq_one j)]
  have mul_vec_eq_zero_of_det_ne_zero : ∀ b, ∀ a ∈ Qq W ⊤ d α j j', Ψ (W.d j b a) = W.d j b (Ψ a) := fun b a v => Ψ.eq_symm_apply.1 (sub_eq_zero.1
    (coefficient_subring_le A h (δ := W.d j b - conjugate_derivation_5 (W.d j b) Ψ.symm) (fun x k => sub_eq_zero.2 (Ψ.eq_symm_apply.2
      ((s1 _ (weighted_characteristic_integral A k)).trans (congrArg _ (s1 x k).symm)))) v))
  have c : (W.c j j' α).map Ψ.toRingHom = W.c j j' β' := by
    have r := (A.hk j j' d α h).1
    have r' := (A.hk j j' d β' h').1
    have e1 : Ψ.toRingHom.comp (W.S j).subtype = (W.S j).subtype := RingHom.ext fun a => s1 _ a.2
    have e2 : Ψ.toRingHom.comp ((W.π α : W.F →+* W.F).comp (W.S j').subtype) = (W.π β' : W.F →+* W.F).comp (W.S j').subtype :=
      RingHom.ext fun a => s2 _ a.2
    have spe_100 : ∀ i a, Ψ.toRingHom (W.d j i ((W.π α : W.F →+* W.F).comp (W.S j').subtype a)) =
        W.d j i ((W.π β' : W.F →+* W.F).comp (W.S j').subtype a) := fun i a =>
      (mul_vec_eq_zero_of_det_ne_zero i _ ((conjugate_diagonal_quadratic_le A h).2 ⟨_, a.2, rfl⟩)).trans (congrArg _ (s2 _ a.2))
    have finite_prime_condition_of_max_valuation_diff : ∀ i, ((W.c j j' α).map (W.d j i)).map Ψ.toRingHom = ((W.c j j' α).map Ψ.toRingHom).map (W.d j i) := fun i =>
      Matrix.ext fun a b => mul_vec_eq_zero_of_det_ne_zero i _ (inverse_and_matrix_entries_mem A h int (reduction_parameter_top A h) a b).2
    refine (int _ _ _ _ _ _ _ _ _ _ _ _ (A.exists_unique_adic_variable_lift j).2.1 (A.exists_unique_adic_variable_lift j').2.1 r' (exists_section_derivative_matrix A h')).1 _ ?_
    generalize (W.π α : W.F →+* W.F).comp (W.S j').subtype = φ at *
    generalize (W.π β' : W.F →+* W.F).comp (W.S j').subtype = φ' at *
    generalize (W.S j).subtype = φ₀ at *
    generalize Ψ.toRingHom = ψ at *
    have m1 : ∀ {p q : Type} (X : Matrix p q _), (X.map φ₀).map ψ = X.map φ₀ := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e1)
    have dot_product_singleton_words : ∀ {p q : Type} (X : Matrix p q _), (X.map φ).map ψ = X.map φ' := fun X => congrArg (X.map ·) (congrArg DFunLike.coe e2)
    refine ⟨r'.ext, ⟨r.lie.1.map ψ.mapMatrix, ?_⟩, ?_, fun i => ?_, ?_⟩
    · have := valuation_matrix_subring.P.matrix_relation_combine_map r.lie.2 ψ
      simp only [m1, dot_product_singleton_words] at this
      exact this
    · have := congrArg (ψ ∘ ·) r.adjoint_sub_eq_smul_imaginary_unit
      simp only [valuation_matrix_subring.BoundedMatrixComparison.ad, valuation_matrix_subring.P.map_matrix_mul_vec_1, valuation_matrix_subring.P.map_matrix_relation_combine, dot_product_singleton_words, map_comp_sub, ← Function.comp_assoc, ← RingHom.coe_comp, e1, e2] at this
      exact this
    · have := congrArg ψ.mapMatrix (r.flat i)
      rw [map_add, map_mul, map_mul, valuation_matrix_subring.BoundedMatrixComparison.estimate_of_single_depth_weight, map_sum] at this
      simp only [RingHom.mapMatrix_apply, finite_prime_condition_of_max_valuation_diff, m1, Matrix.map_smul' _ _ _ ψ.map_mul, dot_product_singleton_words, spe_100] at this
      exact this
    · have := congrArg (·.map ψ) r.jac
      simp only [Matrix.map_mul, m1, dot_product_singleton_words] at this
      exact this.trans (congrArg (· * _) (Matrix.ext fun b i => spe_100 i _))
  have c1 : ∀ a b z, W.IntegralMatrixHypotheses y (W.c j j' α a b) z → W.IntegralMatrixHypotheses y' (W.c j j' β' a b) (σ z) := fun a b z e => c ▸ integral_matrix_hypotheses_of_galois A t m e
  refine ⟨h', c1, fun i l w e => z i l ▸ integral_matrix_hypotheses_of_galois A t m e, fun g g' k l l' e => ?_⟩
  obtain ⟨c₀, p, q⟩ := (A.hk j j' d α h).2 y (C.wf _ _ _ _ m).1 l l'
  obtain ⟨c₁, p', q'⟩ := (A.hk j j' d β' h').2 y' (C.wf _ _ _ _ m).2.1 (level_le_of_galois_compatibility A f m l) (level_le_of_galois_compatibility A f m' l')
  rw [Matrix.mul_assoc, q, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, ← matrix_right_cancel_frame A (C.wf _ _ _ _ m).1 l e,
    Matrix.map_mul, show c₁ = c₀.map σ from Matrix.ext fun a b => (p' a b).lift_unique_of_jacobian (c1 a b _ (p a b))]
end finite_scale_index.extended_lie_algebra.dedekind_integrality_condition_5
