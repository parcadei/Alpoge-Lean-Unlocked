import P.CompatibleLevelOperators_M35776

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Complex Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.LT finite_scale_index.E.ArithmeticCoordinates_2
open LieAlgebra (IsSimple)
open polynomial_differentiation_condition_1 (com_124)
open Submodule (map comap)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤}
theorem exists_lattice_of_bounded_denominators (_ : H.IsCartanSubalgebra) : ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) := by
  classical
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) := ⟨_, inferInstance,
    (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  have g := (Fintype.equivFin ι).symm
  exact ⟨_, ⟨⟨b.A.submatrix g g, b.h ∘ g, b.e ∘ g, b.f ∘ g, by rw [g.surjective.range_comp]; exact b.5, by
    rw [g.surjective.range_comp, g.surjective.range_comp]; exact b.6, b.7.comp g g.injective, nondegenerate_of_det_ne_zero (by
      rw [det_submatrix_equiv_self]; exact b.8.det_ne_zero), fun _ => b.9 _, fun _ _ => b.10 _ _, fun _ _ => b.11 _ _,
    fun _ _ => b.12 _ _, fun _ _ d => b.13 _ _ (g.injective.ne d)⟩⟩⟩
theorem is_transcendence_basis_sum_elim (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) :=
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  exists_lattice_of_bounded_denominators ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
theorem adic_lifting_of_orthogonality {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) (s : b.A.IsSymm) {x y : 𝔤} (h : ∀ t : H, (∃ z : ℂ, ⁅t.1, x⁆ = z • x) ∧
    ∃ z : ℂ, ⁅t.1, y⁆ = z • y) (u : x ∉ H) (v : ⁅x, y⁆ ∉ H) : ⁅x, ⁅x, y⁆⁆ = 0 := by_contra fun d => by
  obtain ⟨J, _, B, w, W⟩ := exists_orbit_chart_basis b
  obtain ⟨N, matrix_family_bilinear_form⟩ := exists_positive_lattice_of_symmetric (paired_anticommutation_of_simple b) s
  let P := fun (y : 𝔤) (v : Fin r → ℤ) => ∀ t : H, ⁅t.1, y⁆ = (∑ k, v k * b.baseSupp k t) • y
  have ex : ∀ y ≠ 0, ∃ j, B.repr y j ≠ 0 := fun y n => Finsupp.ne_iff.1 ((map_ne_zero_iff _ B.repr.injective).2 n)
  have p0 : ∀ y ≠ 0, (∀ t : H, ∃ z : ℂ, ⁅t.1, y⁆ = z • y) → ∃ v, P y v := fun y n k => (ex y n).elim fun j m =>
    ⟨w j, fun t => (k t).elim fun z e => W.ana_100 e m ▸ e⟩
  have p1 : ∀ {y y' v v'}, P y v → P y' v' → P ⁅y, y'⁆ (v + v') := fun a a' t => by
    simp only [leibniz_lie t.1, a t, a' t, smul_lie, lie_smul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, add_smul]
  have p2 : ∀ {y v}, P y v → y ≠ 0 → v ⬝ᵥ b.A *ᵥ v ≤ 2 ∧ (y ∉ H → v ⬝ᵥ b.A *ᵥ v = 2) := fun {y v} a n => by
    obtain ⟨j, m⟩ := ex y n
    by_cases z : v = 0
    · exact ⟨by simp [z], fun k => absurd (normalized_relation_descent (W := H.toSubmodule) B fun j m => W.tor j ((W.wt a m).trans z)) k⟩
    · exact have := matrix_family_bilinear_form.period_quadratic_form_eq_two (W.wt a m ▸ W.definable_coordinate_bounds j (W.wt a m ▸ z) :); ⟨this.le, fun _ => this⟩
  have n1 : x ≠ 0 := fun e => u (e ▸ zero_mem H)
  have power_growth_estimate_of_le_pow : y ≠ 0 := fun e => d (by simp [e])
  obtain ⟨p, a⟩ := p0 x n1 fun t => (h t).1
  obtain ⟨q, a'⟩ := p0 y power_growth_estimate_of_le_pow fun t => (h t).2
  have bracket_quadratic_form_le := (p2 a n1).2 u
  have definable_formula_exists_arrays := (p2 a' power_growth_estimate_of_le_pow).1
  have eva_104 := (p2 (p1 a a') fun e => v (e ▸ zero_mem H)).2 v
  have definable_exists_finite_coefficient_data := (p2 (p1 a (p1 a a')) d).1
  simp only [mulVec_add, add_dotProduct, dotProduct_add] at eva_104 definable_exists_finite_coefficient_data
  omega
end

variable {n : ℕ} {L : IntegralLieBracket n} {S T T₀ : Submodule ℂ (complex_coordinate_condition n ℂ)} {e ε : transform_compatible n ℂ}
theorem InvariantLieSubalgebra.top (s : InvariantLieSubalgebra L S) : InvariantLieSubalgebra L ⊤ := ⟨fun _ _ _ _ => trivial, fun x k a _ => by
  rw [killing_pairing_ne_zero, dot_killing_mul_vec_eq_trace_2, show ad L ℂ x = 0 from ext_iff_mulVec.2 fun b => by
    rw [ad_mul_vec_eq_neg_swap, show _ *ᵥ x = 0 from k b trivial, neg_zero, zero_mulVec], zero_mul, trace_zero],
  s.inv.imp fun _ h => ⟨h.1, fun _ _ => trivial, h.2.2⟩⟩
theorem AuxiliaryHypotheses.exists_simple_lie_retract (h : AuxiliaryHypotheses L S e) (s : InvariantLieSubalgebra L S) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤)
    (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] complex_coordinate_condition n ℂ) (p : complex_coordinate_condition n ℂ →ₗ[ℂ] 𝔤), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧
      ∀ x y, j ⁅x, y⁆ = exists_integral_commutator_expansion L (j x) (j y) := by
  letI := mul_mem_both L ℂ
  letI := la L ℂ
  let K : LieSubalgebra ℂ (complex_coordinate_condition n ℂ) := { LinearMap.eqLocus e.mulVecLin LinearMap.id with
    lie_mem' := fun {a b} (u : e *ᵥ a = a) v => h.eval_eq_zero_of_mapped_theta_vanishing a (u ▸ h.le a) b v }
  obtain ⟨x, x1, deformed_anticommutator⟩ := h.ex
  refine ⟨K, _, _, inferInstance, ⟨fun I => or_iff_not_imp_left.2 fun d => eq_top_iff.2 fun b _ => ?_, fun a => deformed_anticommutator (h.eq_zero_of_fixed_commutator_vanishes s x1
    fun b u => congrArg Subtype.val (a.trivial ⟨b, u⟩ ⟨x, x1⟩))⟩, K.incl.toLinearMap, e.mulVecLin.codRestrict K.toSubmodule h.eval_product_coeff_relation,
    fun x => Subtype.ext x.2, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (Submodule.ne_bot_iff I.toSubmodule).1 (mt (LieSubmodule.toSubmodule_eq_bot I).1 d)
  obtain ⟨c, c1, c2⟩ := h.min (I.toSubmodule.map K.incl.toLinearMap) (fun a u _ ⟨c, v, w⟩ t => ⟨⁅(⟨_, h.eval_product_coeff_relation a⟩ : K), c⁆,
    I.lie_mem v, (congrArg (exists_integral_commutator_expansion L _) w).trans (h.arithmeticAction_1 s (s.sub a u) t).symm⟩) z ⟨z, map_zeta_ratio_inv_action, rfl⟩ z.2 (fun d => determinant_product_equations_of_fintype (Subtype.ext d)) b
  exact (Subtype.ext (c2.trans b.2) : c = b) ▸ c1
variable (L S T) in
def OrthogonalParitySystem : Prop := (∀ t ∈ T, (∀ b ∈ S, exists_integral_commutator_expansion L t b ∈ S) ∧ ∀ t' ∈ T, exists_integral_commutator_expansion L t t' = 0) ∧ ∀ z ∈ S, (∀ t ∈ T, exists_integral_commutator_expansion L t (exists_integral_commutator_expansion L t z) = 0) → z ∈ T
theorem AuxiliaryHypotheses.tor (h : AuxiliaryHypotheses L S e) (s : InvariantLieSubalgebra L S) (c : OrthogonalParitySystem L S T) : ∀ t ∈ T, e *ᵥ t ∈ T := fun t u => c.2 _ (h.le t) fun a v => by
  rw [← h.commute_local_parameter_pow s (c.1 a v).1, (c.1 a v).2 t u, mulVec_zero, exists_integral_commutator_expansion, mulVec_zero]
theorem AuxiliaryHypotheses.is_transcendence_basis_sum_elim (h : AuxiliaryHypotheses L S e) (s : InvariantLieSubalgebra L S) (c : OrthogonalParitySystem L S T) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤)
    (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] complex_coordinate_condition n ℂ) (p : complex_coordinate_condition n ℂ →ₗ[ℂ] 𝔤) (H : LieSubalgebra ℂ 𝔤) (r : ℕ)
    (_ : LieAlgebra.Basis (Fin r) H), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧ (∀ x, e *ᵥ j x = j x) ∧
      (∀ x, x ∈ H ↔ j x ∈ T) ∧ ∀ a, (∀ b ∈ S, exists_integral_commutator_expansion L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = exists_integral_commutator_expansion L a (j y) := by
  obtain ⟨𝔤, _, _, _, _, j, p, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := h.exists_simple_lie_retract s
  have coordinate_ratio_bound : ∀ x, e *ᵥ j x = j x := fun x => by rw [← deriv_eq_sub_base_value, derivation_coordinate_eq_sum]
  have h_loc_22924 : ∀ a, (∀ b ∈ S, exists_integral_commutator_expansion L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = exists_integral_commutator_expansion L a (j y) := fun a u y => by rw [tensor_valuation_bound, deriv_eq_sub_base_value, ← h.arithmeticAction_1 s u (coordinate_ratio_bound y)]
  have h_loc_21479 : ∀ x y, j x ∈ T → j y ∈ T → ⁅x, y⁆ = 0 := fun x y u v => by rw [← derivation_coordinate_eq_sum ⁅x, y⁆, tensor_valuation_bound, (c.1 _ u).2 _ v, map_zero]
  obtain ⟨r, ⟨b⟩⟩ := R.is_transcendence_basis_sum_elim (H := ⟨T.comap j, fun u v => Set.mem_of_eq_of_mem (h_loc_21479 _ _ u v) (zero_mem (T.comap j))⟩)
    (fun x u y v => h_loc_21479 x y u v) fun y k => c.2 _ (coordinate_ratio_bound y ▸ h.le _) fun t u => by
      rw [← h_loc_22924 t (c.1 t u).1, ← h_loc_22924 t (c.1 t u).1, k _ (show j (p t) ∈ T from deriv_eq_sub_base_value t ▸ h.tor s c t u), map_zero]
  exact ⟨𝔤, _, _, ‹_›, ‹_›, j, p, _, r, b, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, coordinate_ratio_bound, fun _ => Iff.rfl, h_loc_22924⟩
variable (L) in
abbrev weighted_idempotent_presentation (a : complex_coordinate_condition n ℂ) (z : ℂ) := Module.End.eigenspace (ad L ℂ a).mulVecLin z
variable (L e) in
abbrev common_zero_iff_of_span_eq := ⨅ a ∈ LinearMap.range e.mulVecLin, LinearMap.ker (ad L ℂ a).mulVecLin
theorem weighted_presentation_iff_eigenvector {a y : complex_coordinate_condition n ℂ} {z : ℂ} : y ∈ weighted_idempotent_presentation L a z ↔ exists_integral_commutator_expansion L a y = z • y := Module.End.mem_eigenspace_iff

theorem conjugate_coordinate_bound (ty : polynomial_support_condition_2) (dyadic_quadratic_valuation_bound : Lie.uniform_valuative_condition) (s : InvariantLieSubalgebra L S) (h : AuxiliaryHypotheses L S e) (h₀ : AuxiliaryHypotheses L ⊤ ε) (eval_product_coeff_relation : ε * e = e) (c : OrthogonalParitySystem L ⊤ T) (c₀ : OrthogonalParitySystem L S T₀)
    (l : T₀ ≤ T) {m : (ℂ ≃+* ℂ) → complex_coordinate_condition n ℂ} (m1 : ∀ σ, m σ ∈ T₀ ∧ ∀ y, exists_integral_commutator_expansion L (m σ) (exists_integral_commutator_expansion L (m σ) (exists_integral_commutator_expansion L (m σ) y)) = exists_integral_commutator_expansion L (m σ) y)
    (nonarchimedean_sum_le_one_mul : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : complex_coordinate_condition n ℂ →ₗ[ℂ] Matrix ι ι ℂ), (∀ a, R (e *ᵥ a) = R a) →
      (∀ a, (∀ b ∈ S, exists_integral_commutator_expansion L a b ∈ S) → ∀ b, R (exists_integral_commutator_expansion L a b) = R a * R b - R b * R a) →
      (∀ σ, ∃ X, X * X = -1 ∧ ∀ b, X * R b - R b * X = (2 * I) • R (exists_integral_commutator_expansion L (m σ) b)) → R = 0) :
    (∀ y, (∀ t ∈ T₀, e *ᵥ t = t → exists_integral_commutator_expansion L t y = 0) → y ∈ LinearMap.range e.mulVecLin ⊔ common_zero_iff_of_span_eq L e) ∧
    4 ≤ finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ T₀) ∧ ∃ σ ν, (∀ a b c, ε *ᵥ a = a → (∀ s ∈ T, (∃ z, a ∈ weighted_idempotent_presentation L s z) ∧
      ∃ z, b ∈ weighted_idempotent_presentation L s z) → a ∉ T → c = exists_integral_commutator_expansion L a b → c ∉ T → exists_integral_commutator_expansion L a c = 0) ∧ ν ∈ T ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, weighted_idempotent_presentation L ν i = ⊤ ∧
      finrank ℂ ↥(common_zero_iff_of_span_eq L e ⊓ weighted_idempotent_presentation L (ε *ᵥ m σ) 1) < finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ weighted_idempotent_presentation L (ε *ᵥ m σ) 1) ∧
      ((ε *ᵥ m σ ∈ LinearMap.range e.mulVecLin ∧ ⨆ i : ℤ, weighted_idempotent_presentation L ν (2 * i) = LinearMap.range e.mulVecLin ⊔ common_zero_iff_of_span_eq L e) ∨
        ((weighted_idempotent_presentation L ν 0).map ε.mulVecLin = LinearMap.range e.mulVecLin ⊔ T.map ε.mulVecLin ∧ finrank ℂ (T.map ε.mulVecLin) ≤ 7)) := by
  obtain ⟨𝔤, _, _, _, _, j, p, H, r, b, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, coordinate_ratio_bound, h_loc_22924⟩ := h₀.is_transcendence_basis_sum_elim s.top c
  obtain ⟨𝔰, _, _, _, _, i, q, H', r', b', ist_101, ite_101, ite_102, fou_104, iterate_five_apply⟩ := h.is_transcendence_basis_sum_elim s c₀
  replace h_loc_22924 := fun a => h_loc_22924 a fun _ _ => trivial
  have matrix_factor_eq_of_mul_eq : Function.Injective j := Function.LeftInverse.injective derivation_coordinate_eq_sum
  have ii : Function.Injective i := Function.LeftInverse.injective ist_101
  have h_loc_21479 : ∀ x y, exists_integral_commutator_expansion L (j x) y = j ⁅x, p y⁆ := fun x y => by rw [← lie_skew, map_neg, h_loc_22924, exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap]
  have iterate_six_apply : ∀ a, (∀ b ∈ S, exists_integral_commutator_expansion L a b ∈ S) → ∀ y, q (exists_integral_commutator_expansion L a y) = ⁅q a, q y⁆ := fun a u y => ii (by rw [iterate_five_apply a u, ite_101, ite_101, h.commute_local_parameter_pow s u])
  have pair_eq_code_of_equality : ∀ z, j (p (i z)) = i z := fun z => by rw [deriv_eq_sub_base_value, ← ite_102, mulVec_mulVec, eval_product_coeff_relation]
  obtain ⟨f, f1⟩ : ∃ f : 𝔰 →ₗ⁅ℂ⁆ 𝔤, ∀ z, j (f z) = i z := ⟨⟨p.comp i, fun {x y} => matrix_factor_eq_of_mul_eq (show j (p (i _)) = j ⁅p (i x), p (i y)⁆ by
    rw [pair_eq_code_of_equality, h_loc_22924, pair_eq_code_of_equality, ← iterate_five_apply _ (s.sub _ (ite_102 x ▸ h.le _)), ist_101])⟩, pair_eq_code_of_equality⟩
  have group_action_of_lie_data : Function.Injective f := fun x y u => ii (by rw [← f1, u, f1])
  have ac : ∀ σ, MultiplicativeBifiltration f (p (m σ)) (⟨q (m σ), (fou_104 _).2 (ite_101 _ ▸ h.tor s c₀ _ (m1 σ).1)⟩ : H') := fun σ y =>
    matrix_factor_eq_of_mul_eq (by rw [h_loc_22924, f1, f1, iterate_five_apply _ (c₀.1 _ (m1 σ).1).1])
  have eventually_one_le_weighted_norm_sq : ∀ σ, LieAlgebra.ad ℂ 𝔤 (p (m σ)) ^ 3 = LieAlgebra.ad ℂ 𝔤 (p (m σ)) := fun σ => LinearMap.ext fun y =>
    matrix_factor_eq_of_mul_eq (show j ⁅_, ⁅_, ⁅_, y⁆⁆⁆ = j ⁅_, y⁆ by simp only [h_loc_22924, (m1 σ).2])
  have shifted_commutator_sandwich_eq_zero : common_zero_iff_of_span_eq L e = (commute_cast_adjoint f).comap p := Submodule.ext fun y => by
    simp only [commute_cast_adjoint, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, LieAlgebra.ad_apply, ← map_eq_zero_iff j matrix_factor_eq_of_mul_eq,
      ← h_loc_21479, f1]
    exact ⟨fun k z => k _ ⟨_, ite_102 z⟩, fun k _ ⟨a, u⟩ => ((ite_101 a).trans u) ▸ k (q a)⟩
  have mul_106 : LinearMap.range e.mulVecLin = f.range.toSubmodule.map j := le_antisymm (fun _ ⟨a, u⟩ =>
    ⟨_, ⟨q a, rfl⟩, (f1 _).trans ((ite_101 a).trans u)⟩) fun _ ⟨_, ⟨z, u⟩, v⟩ => ⟨i z, (ite_102 z).trans ((f1 z).symm.trans ((congrArg j u).trans v))⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ A B : Submodule ℂ 𝔤, A.map j ⊔ B.comap p = (A ⊔ B).comap p := fun A B => le_antisymm (sup_le (fun _ ⟨a, u, v⟩ =>
    v ▸ Submodule.mem_comap.2 ((derivation_coordinate_eq_sum a).symm ▸ Submodule.mem_sup_left u)) (Submodule.comap_mono le_sup_right)) fun y u => by
      obtain ⟨a, v, d, w, t⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 u)
      exact Submodule.mem_sup.2 ⟨_, ⟨a, v, rfl⟩, y - j a, Submodule.mem_comap.2 (by
        rwa [map_sub, derivation_coordinate_eq_sum, ← t, add_sub_cancel_left]), add_sub_cancel _ _⟩
  have scaled_product_le_scaled_sq : ∀ x z, (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).map j ≤ weighted_idempotent_presentation L (j x) z ∧
      weighted_idempotent_presentation L (j x) z ≤ (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).comap p := fun x z =>
    ⟨fun _ ⟨y, u, v⟩ => v ▸ weighted_presentation_iff_eigenvector.2 (by rw [h_loc_21479, derivation_coordinate_eq_sum, ← map_smul]; exact congrArg j (Module.End.mem_eigenspace_iff.1 u)),
      fun y u => Module.End.mem_eigenspace_iff.2 (by rw [← map_smul, ← weighted_presentation_iff_eigenvector.1 u, h_loc_21479, derivation_coordinate_eq_sum]; rfl)⟩
  have connected_invariant_open_comparison : ∀ x, ⨆ k : ℤ, weighted_idempotent_presentation L (j x) k = (Lie.exists_base_coordinates_of_galois_stable_line x).comap p := fun x => le_antisymm
    (iSup_le fun k => (scaled_product_le_scaled_sq x k).2.trans (Submodule.comap_mono (le_iSup (fun k : ℤ => Module.End.eigenspace _ (k : ℂ)) k))) (by
      rw [← sup_bot_eq (Lie.exists_base_coordinates_of_galois_stable_line x), ← ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Lie.exists_base_coordinates_of_galois_stable_line, Submodule.map_iSup]
      exact sup_le (iSup_mono fun k => (scaled_product_le_scaled_sq x k).1) (le_iSup_of_le 0 fun y (u : p y = 0) => weighted_presentation_iff_eigenvector.2 (by simp [h_loc_21479, u])))
  have card_orthogonal_set_le : ∀ x, weighted_idempotent_presentation L (j x) 1 = (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1).map j := fun x => le_antisymm (fun y u =>
    ⟨_, (scaled_product_le_scaled_sq x 1).2 u, by rw [← one_smul ℂ y, ← weighted_presentation_iff_eigenvector.1 u, h_loc_21479, derivation_coordinate_eq_sum]⟩) (scaled_product_le_scaled_sq x 1).1
  have differential_generating_system_seven : ∀ A B : Submodule ℂ 𝔤, A.comap p ⊓ B.map j = (A ⊓ B).map j := fun A B => Submodule.ext fun y =>
    ⟨fun ⟨u, z, v, w⟩ => ⟨z, ⟨derivation_coordinate_eq_sum z ▸ w ▸ Submodule.mem_comap.1 u, v⟩, w⟩, fun ⟨z, v, w⟩ =>
      ⟨w ▸ Submodule.mem_comap.2 ((derivation_coordinate_eq_sum z).symm ▸ v.1), z, v.2, w⟩⟩
  have differential_generating_system_2 : ∀ A : Submodule ℂ 𝔤, finrank ℂ (A.map j) = finrank ℂ A := fun A => (Submodule.equivMapOfInjective j matrix_factor_eq_of_mul_eq A).finrank_eq.symm
  have differential_generating_system : T.map ε.mulVecLin = H.toSubmodule.map j := le_antisymm (fun _ ⟨t, u, v⟩ => ⟨p t, (coordinate_ratio_bound _).2 (deriv_eq_sub_base_value t ▸ h₀.tor s.top c t u),
    (deriv_eq_sub_base_value t).trans v⟩) fun _ ⟨x, u, v⟩ => ⟨j x, (coordinate_ratio_bound x).1 u, (tensor_valuation_bound x).trans v⟩
  have n1 : ∃ x ∈ Set.range fun σ => p (m σ), x ∉ commute_cast_adjoint f := by
    by_contra! k
    obtain ⟨x, x1, deformed_anticommutator⟩ := h.ex
    have := LinearMap.congr_fun (nonarchimedean_sum_le_one_mul _ ((matrix_to_derivation_polynomial L ℂ).comp e.mulVecLin) (fun a => congrArg (ad L ℂ) (h.eval_product_coeff_relation a)) (fun a u y =>
      (congrArg (ad L ℂ) (h.hom s u y)).trans (ad_mul_vec_eq_commutator _ _)) fun σ => ⟨I • 1, by simp [smul_smul], fun y => by
        rw [LinearMap.comp_apply _ _ (exists_integral_commutator_expansion L _ _), mulVecLin_apply, h.commute_local_parameter_pow s (c₀.1 _ (m1 σ).1).1, ← ite_101, ← f1, ← h_loc_22924,
          LT.mem_matrix_centralizer_iff.1 (k _ ⟨σ, rfl⟩)]
        simp⟩) x
    exact deformed_anticommutator (h.eq_zero_of_fixed_commutator_vanishes s x1 fun y _ => by rw [exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, ← x1, show ad L ℂ (e *ᵥ x) = 0 from this, zero_mulVec, neg_zero])
  have power_growth_estimate_of_le_pow : ¬ Lie.Ab b'.A (derivation_bound_of_polynomial_system (fun i => f (b'.e i)) (Set.range fun σ => p (m σ))) := fun a => by
    obtain ⟨t, ρ, tendsto_inv_pow_at_top_zero, r1, r2⟩ := exists_finite_basis_subset dyadic_quadratic_valuation_bound b' a
    refine tendsto_inv_pow_at_top_zero (LinearMap.ext fun z => ist_101 z ▸ LinearMap.congr_fun (nonarchimedean_sum_le_one_mul t (ρ.comp q) (fun a => congrArg ρ (by rw [← ite_101, ist_101]))
      (fun a u y => (congrArg ρ (iterate_six_apply a u y)).trans (r1 _ _)) fun σ => ?_) (i z))
    obtain ⟨μ, v, -⟩ := (ac σ).min (b' := b') group_action_of_lie_data (eventually_one_le_weighted_norm_sq σ)
    exact (r2 _ μ ⟨_, ⟨σ, rfl⟩, fun k => ((ac σ).lie_generators_eq_smul k).1.trans (by rw [v, Int.cast_smul_eq_zsmul])⟩ v).imp fun X k =>
      ⟨k.1, fun y => (k.2 _).trans (congrArg (fun z => (2 * I) • ρ z) (iterate_six_apply _ (c₀.1 _ (m1 σ).1).1 y).symm)⟩
  obtain ⟨t1, t2, -, matrix_submodule_bound_combined, _, ⟨σ, rfl⟩, ν, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization⟩ := ty 𝔤 H r b 𝔰 H' r' b' f _
    (fun z => n1.elim fun x u => u.2 (LT.mem_matrix_centralizer_iff.2 fun y => by simp [z]))
    (fun _ ⟨z, u, v⟩ => (coordinate_ratio_bound _).2 (((congrArg j v).symm.trans (f1 z)) ▸ l ((fou_104 z).1 u))) (Set.forall_mem_range.2 fun σ =>
      ⟨(coordinate_ratio_bound _).2 (deriv_eq_sub_base_value _ ▸ h₀.tor s.top c _ (l (m1 σ).1)), eventually_one_le_weighted_norm_sq σ, (LieSubalgebra.mem_normalizer_iff _ _).2 fun _ ⟨z, u⟩ =>
        ⟨_, (ac σ z).symm.trans (congrArg _ u)⟩⟩) n1 power_growth_estimate_of_le_pow
  refine ⟨fun y k => ?_, t2.trans ((Submodule.equivMapOfInjective i ii H'.toSubmodule).finrank_eq.trans_le (Submodule.finrank_mono
    fun _ ⟨z, u, v⟩ => v ▸ ⟨⟨_, ite_102 z⟩, (fou_104 z).1 u⟩)), σ, j ν, fun a y d u v w e' w' => ?_, (coordinate_ratio_bound ν).1 integral_base_of_positive_level, tensor_valuation_bound ν, ?_, ?_,
    prime_condition_of_torsion_uniformization.imp (fun t => ⟨mul_106.ge ⟨_, t.1, deriv_eq_sub_base_value _⟩, ?_⟩) fun t => ⟨?_, differential_generating_system ▸ (differential_generating_system_2 _).trans_le t.2⟩⟩
  · rw [shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
    exact matrix_submodule_bound_combined _ fun x u => matrix_factor_eq_of_mul_eq (by rw [← h_loc_21479, f1, k _ ((fou_104 x).1 u) (ite_102 x), map_zero])
  · obtain ⟨a, rfl⟩ : ∃ x, j x = a := ⟨p a, (deriv_eq_sub_base_value a).trans u⟩
    rw [h_loc_21479] at e'
    subst e'
    rw [h_loc_21479, derivation_coordinate_eq_sum, adic_lifting_of_orthogonality b t1 (fun t => (v _ ((coordinate_ratio_bound _).1 t.2)).imp (Exists.imp fun z k => derivation_coordinate_eq_sum a ▸ Module.End.mem_eigenspace_iff.1
      ((scaled_product_le_scaled_sq _ z).2 k)) (Exists.imp fun z k => Module.End.mem_eigenspace_iff.1 ((scaled_product_le_scaled_sq _ z).2 k))) (mt (coordinate_ratio_bound _).1 w) (mt (coordinate_ratio_bound _).1 w'),
      map_zero]
  · rw [connected_invariant_open_comparison, valuation_of_lie_reduction_1, Submodule.comap_top]
  · rwa [← deriv_eq_sub_base_value, card_orthogonal_set_le, shifted_commutator_sandwich_eq_zero, mul_106, differential_generating_system_seven, ← Submodule.map_inf _ matrix_factor_eq_of_mul_eq, differential_generating_system_2, differential_generating_system_2]
  · rw [shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← t.2, ← connected_invariant_open_comparison]
    refine iSup_congr fun k => Submodule.ext fun y => ?_
    rw [weighted_presentation_iff_eigenvector, weighted_presentation_iff_eigenvector, map_smul, exists_integral_commutator_expansion, exists_integral_commutator_expansion, ad_smul_of_comm_ring, smul_mulVec, inv_smul_eq_iff₀ two_ne_zero, smul_smul]
  · rw [mul_106, differential_generating_system, ← Submodule.map_sup, ← t.1, ← Module.End.eigenspace_zero]
    exact le_antisymm (fun _ ⟨y, u, v⟩ => ⟨_, (scaled_product_le_scaled_sq ν 0).2 u, (deriv_eq_sub_base_value y).trans v⟩) fun _ ⟨y, u, v⟩ =>
      ⟨_, (scaled_product_le_scaled_sq ν 0).1 ⟨y, u, rfl⟩, (tensor_valuation_bound y).trans v⟩

end finite_scale_index.indexed_polynomial_row.R
