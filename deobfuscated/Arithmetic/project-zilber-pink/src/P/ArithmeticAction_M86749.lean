import P.MapAevalEqZeroOfKerLe_M21020
import P.EvalTwoRelationOfAlgebraicCoefficients_M77925
import P.IsolateWeightComponent_M46480
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.PairingRadicalEqZero_M95035
import P.SiegelZilberPinkHeightBound_M91952
import P.HeightBoundReduction_M84747

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Complex finite_scale_index.L finite_scale_index.LT finite_scale_index.E.ArithmeticCoordinates_2
open polynomial_differentiation_condition_1 (com_124)
variable {n : ℕ} (L : IntegralLieBracket n) (S : Submodule ℂ (complex_coordinate_condition n ℂ))

abbrev exists_integral_commutator_expansion (a b : complex_coordinate_condition n ℂ) : complex_coordinate_condition n ℂ := ad L ℂ a *ᵥ b
abbrev killing_pairing_ne_zero (a b : complex_coordinate_condition n ℂ) : ℂ := a ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ b
structure InvariantLieSubalgebra : Prop where
  sub : ∀ a ∈ S, ∀ b ∈ S, exists_integral_commutator_expansion L a b ∈ S
  eve_101 : ∀ x, (∀ a ∈ S, exists_integral_commutator_expansion L a x = 0) → ∀ a ∈ S, killing_pairing_ne_zero L x a = 0
  inv : ∃ c : complex_coordinate_condition n ℂ → complex_coordinate_condition n ℂ, (∀ a b, c (exists_integral_commutator_expansion L a (c b)) = exists_integral_commutator_expansion L (c a) b) ∧ (∀ a ∈ S, c a ∈ S) ∧ ∀ a, killing_pairing_ne_zero L a (c a) = 0 → a = 0
structure AuxiliaryHypotheses (e : transform_compatible n ℂ) : Prop where
  id : e * e = e
  uniform_bound_self_adjoint_integral_matrix : ∀ a b, killing_pairing_ne_zero L (e *ᵥ a) b = killing_pairing_ne_zero L a (e *ᵥ b)
  ne : e ≠ 0
  le : ∀ a, e *ᵥ a ∈ S
  eval_eq_zero_of_mapped_theta_vanishing : ∀ a ∈ S, ∀ b, e *ᵥ b = b → e *ᵥ exists_integral_commutator_expansion L a b = exists_integral_commutator_expansion L a b
  min : ∀ W : Submodule ℂ (complex_coordinate_condition n ℂ), (∀ a ∈ S, ∀ b ∈ W, e *ᵥ b = b → exists_integral_commutator_expansion L a b ∈ W) → ∀ x ∈ W, e *ᵥ x = x → x ≠ 0 → ∀ b, e *ᵥ b ∈ W
variable {L S} {e e' ω : transform_compatible n ℂ} {a b x : complex_coordinate_condition n ℂ}
theorem killing_pairing_invariant (a b x : complex_coordinate_condition n ℂ) : killing_pairing_ne_zero L (exists_integral_commutator_expansion L a b) x = killing_pairing_ne_zero L a (exists_integral_commutator_expansion L b x) := by
  rw [killing_pairing_ne_zero, exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, neg_dotProduct, ad_skew_adjoint, neg_neg]
theorem adjoint_iff_pairing_eq : eᵀ * scaled_mul_mem_filtration L ℂ = scaled_mul_mem_filtration L ℂ * e' ↔ ∀ a b, killing_pairing_ne_zero L (e *ᵥ a) b = killing_pairing_ne_zero L a (e' *ᵥ b) := by
  simp only [killing_pairing_ne_zero, ← vecMul_transpose e, ← dotProduct_mulVec, mulVec_mulVec]
  exact ⟨fun h _ _ => by rw [h], exists_endomorphism_of_transcendence_basis⟩
theorem range_condition_iff_auxiliary (i : e * e = e) (s : ∀ a b, killing_pairing_ne_zero L (e *ᵥ a) b = killing_pairing_ne_zero L a (e *ᵥ b)) : Minimal (fun V : Submodule ℂ _ =>
    V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, exists_integral_commutator_expansion L a b ∈ V) (LinearMap.range e.mulVecLin) ↔ AuxiliaryHypotheses L S e := by
  have m : ∀ b, b ∈ LinearMap.range e.mulVecLin ↔ e *ᵥ b = b := fun b =>
    ⟨fun ⟨c, h⟩ => by rw [← h, mulVecLin_apply, mulVec_mulVec, i], fun h => ⟨b, h⟩⟩
  refine ⟨fun h => ⟨i, s, fun z => h.1.1 (by simp [z]), fun a => h.1.2.1 ⟨a, rfl⟩, fun a u b v => (m _).1 (h.1.2.2 a u b ((m b).2 v)),
    fun W w x u v d b => (h.2 (y := W ⊓ LinearMap.range e.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨u, x, v⟩, d⟩, inf_le_right.trans h.1.2.1, fun a u b v =>
      ⟨w a u b v.1 ((m b).1 v.2), h.1.2.2 a u b v.2⟩⟩ inf_le_right ⟨b, rfl⟩).1⟩, fun h => ⟨⟨fun z => h.ne (ext_iff_mulVec.2 fun v =>
    (z.le ⟨v, rfl⟩).trans (zero_mulVec v).symm), fun _ ⟨a, u⟩ => u ▸ h.le a, fun a u b v => (m _).2 (h.eval_eq_zero_of_mapped_theta_vanishing a u b ((m b).1 v))⟩,
    fun W w l _ ⟨b, u⟩ => ?_⟩⟩
  obtain ⟨x, v, d⟩ := (Submodule.ne_bot_iff _).1 w.1
  exact u ▸ h.min W (fun a u b v _ => w.2.2 a u b v) x v ((m x).1 (l v)) d b
namespace InvariantLieSubalgebra
variable (s : InvariantLieSubalgebra L S)
include s
theorem faithful_killing_representation (h : ∀ b, killing_pairing_ne_zero L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _)
theorem eq_zero_of_pairing_vanishes_1 (u : a ∈ S) (h : ∀ b ∈ S, killing_pairing_ne_zero L a b = 0) : a = 0 := s.inv.elim fun _ c => c.2.2 a (h _ (c.2.1 a u))
theorem ext (h : ∀ x, killing_pairing_ne_zero L a x = killing_pairing_ne_zero L b x) : a = b := sub_eq_zero.1 (s.faithful_killing_representation fun x => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 (h x)))
theorem eq_zero_of_killing_orthogonal_1 {I : Submodule ℂ (complex_coordinate_condition n ℂ)} (l : I ≤ S) (i : ∀ a ∈ S, ∀ b ∈ I, exists_integral_commutator_expansion L a b ∈ I) :
    ∀ w ∈ I, (∀ x ∈ I, killing_pairing_ne_zero L w x = 0) → w = 0 := by
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := s.inv
  refine fun w u k => s.eq_zero_of_pairing_vanishes_1 (l u) (s.eve_101 w fun a v => curve_point_vanishing_of_fiber_hypotheses _ ?_)
  have := i a v w u
  rw [killing_pairing_invariant, curve_point_vanishing_of_fiber_hypotheses (exists_integral_commutator_expansion L w (c (exists_integral_commutator_expansion L a w))) (by rw [c1, killing_pairing_invariant]; exact k _ (i _ (c2 _ (l this)) _ (i _ (c2 w (l u)) _ this))), killing_pairing_ne_zero,
    mulVec_zero, dotProduct_zero]
end InvariantLieSubalgebra
namespace AuxiliaryHypotheses
variable (h : AuxiliaryHypotheses L S e)
include h
theorem eval_product_coeff_relation (a : complex_coordinate_condition n ℂ) : e *ᵥ e *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, h.id]
theorem ex : ∃ x, e *ᵥ x = x ∧ x ≠ 0 := (not_forall.1 fun z => h.ne (ext_iff_mulVec.2 z)).elim fun v z =>
  ⟨e *ᵥ v, h.eval_product_coeff_relation v, zero_mulVec v ▸ z⟩
theorem det_eq_schur_complement_of_one (T : transform_compatible n ℂ) (t : ∀ b, e *ᵥ b = b → e *ᵥ T *ᵥ b = T *ᵥ b ∧ ∀ a ∈ S, T *ᵥ exists_integral_commutator_expansion L a b = exists_integral_commutator_expansion L a (T *ᵥ b)) :
    ∃ z : ℂ, T * e = z • e := by
  obtain ⟨x, x1, deformed_anticommutator⟩ := h.ex
  let H := LinearMap.eqLocus e.mulVecLin LinearMap.id
  haveI : Nontrivial H := ⟨⟨x, x1⟩, 0, fun u => deformed_anticommutator (congrArg Subtype.val u)⟩
  obtain ⟨z, v, u⟩ := (Module.End.exists_eigenvalue (T.mulVecLin.restrict (p := H) (q := H) fun b u => (t b u).1)).imp
    fun _ => Module.End.HasEigenvalue.exists_hasEigenvector
  refine ⟨z, ext_iff_mulVec.2 fun b => ?_⟩
  rw [← mulVec_mulVec, smul_mulVec]
  have m : ∀ b, b ∈ Module.End.eigenspace T.mulVecLin z ↔ T *ᵥ b = z • b := fun _ => Module.End.mem_eigenspace_iff
  exact (m _).1 (h.min _ (fun a u b v w => (m _).2 (((t b w).2 a u).trans ((congrArg _ ((m b).1 v)).trans (mulVec_smul _ _ _))))
    v.1 ((m _).2 (congrArg Subtype.val u.apply_eq_smul)) v.2 (fun d => u.2 (Subtype.ext d)) b)
variable (s : InvariantLieSubalgebra L S)
include s
theorem faithful_killing_representation (u : e *ᵥ a = a) (k : ∀ b, e *ᵥ b = b → killing_pairing_ne_zero L a b = 0) : a = 0 := s.faithful_killing_representation fun b => by rw [← u, h.uniform_bound_self_adjoint_integral_matrix, k _ (h.eval_product_coeff_relation b)]
theorem arithmeticAction_1 (N : ∀ b ∈ S, exists_integral_commutator_expansion L a b ∈ S) (u : e *ᵥ b = b) : exists_integral_commutator_expansion L a b = exists_integral_commutator_expansion L (e *ᵥ a) b :=
  sub_eq_zero.1 (s.eq_zero_of_pairing_vanishes_1 (sub_mem (N b (u ▸ h.le b)) (s.sub _ (h.le a) _ (u ▸ h.le b))) fun x v => (sub_dotProduct _ _ _).trans
    (sub_eq_zero.2 ((killing_pairing_invariant _ _ _).trans (Eq.symm ((killing_pairing_invariant _ _ _).trans (by
      rw [h.uniform_bound_self_adjoint_integral_matrix, exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap b, mulVec_neg, h.eval_eq_zero_of_mapped_theta_vanishing x v b u]))))))
theorem exists_spanning_field_generators (N : ∀ b ∈ S, exists_integral_commutator_expansion L a b ∈ S) (u : e *ᵥ b = b) : e *ᵥ exists_integral_commutator_expansion L a b = exists_integral_commutator_expansion L a b := by
  rw [h.arithmeticAction_1 s N u, h.eval_eq_zero_of_mapped_theta_vanishing _ (h.le a) b u]
theorem commute_local_parameter_pow (N : ∀ b ∈ S, exists_integral_commutator_expansion L a b ∈ S) (x : complex_coordinate_condition n ℂ) : e *ᵥ exists_integral_commutator_expansion L a x = exists_integral_commutator_expansion L a (e *ᵥ x) := s.ext fun b => by
  rw [← h.exists_spanning_field_generators s N (h.eval_product_coeff_relation x), h.uniform_bound_self_adjoint_integral_matrix, h.uniform_bound_self_adjoint_integral_matrix, killing_pairing_ne_zero, killing_pairing_ne_zero, ad_skew_adjoint, ad_skew_adjoint]
  exact congrArg Neg.neg ((congrArg (killing_pairing_ne_zero L x) (h.exists_spanning_field_generators s N (h.eval_product_coeff_relation b)).symm).trans (h.uniform_bound_self_adjoint_integral_matrix _ _).symm)
theorem hom (N : ∀ b ∈ S, exists_integral_commutator_expansion L a b ∈ S) (x : complex_coordinate_condition n ℂ) : e *ᵥ exists_integral_commutator_expansion L a x = exists_integral_commutator_expansion L (e *ᵥ a) (e *ᵥ x) := by
  rw [h.commute_local_parameter_pow s N, h.arithmeticAction_1 s N (h.eval_product_coeff_relation x)]
theorem eq_zero_of_fixed_commutator_vanishes (u : e *ᵥ x = x) (k : ∀ b, e *ᵥ b = b → exists_integral_commutator_expansion L b x = 0) : x = 0 :=
  s.eq_zero_of_pairing_vanishes_1 (u ▸ h.le x) (s.eve_101 x fun a v => (h.arithmeticAction_1 s (s.sub a v) u).trans (k _ (h.eval_product_coeff_relation a)))
theorem exists_common_valuation_denominator (c : ω ∈ eval_two_relation_of_algebraic_coefficients L ℂ) (o : ∀ a ∈ S, ω *ᵥ a ∈ S) : ∃ z : ℂ, ω * e = z • e ∧ e * ω = z • e := by
  have k : ∀ a b, ω *ᵥ exists_integral_commutator_expansion L a b = exists_integral_commutator_expansion L a (ω *ᵥ b) := fun a b => by rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, mulVec_mulVec, mulVec_mulVec, chain_matrix_conditions_iff_descends.1 c]
  have l : ∀ b, e *ᵥ b = b → e *ᵥ ω *ᵥ b = ω *ᵥ b := fun b u => sub_eq_zero.1 (s.eq_zero_of_pairing_vanishes_1 (sub_mem (h.le _) (o b (u ▸ h.le b)))
    (s.eve_101 _ fun a v => by
      rw [exists_integral_commutator_expansion, mulVec_sub, sub_eq_zero]
      refine (h.commute_local_parameter_pow s (s.sub a v) _).symm.trans ?_
      rw [exists_integral_commutator_expansion, mulVec_mulVec b, ← chain_matrix_conditions_iff_descends.1 c, ← ad_rat_cast c, h.eval_eq_zero_of_mapped_theta_vanishing _ (o a v) b u]))
  obtain ⟨z, u⟩ := h.det_eq_schur_complement_of_one ω fun b u => ⟨l b u, fun a _ => k a b⟩
  refine ⟨z, u, ext_iff_mulVec.2 fun a => s.ext fun b => ?_⟩
  rw [← mulVec_mulVec, h.uniform_bound_self_adjoint_integral_matrix, killing_pairing_ne_zero, mul_vec_pairing_self_adjoint c, mulVec_mulVec b, u, smul_mulVec, smul_mulVec, mulVec_smul, dotProduct_smul, killing_pairing_ne_zero,
    smul_dotProduct]
  exact congrArg _ (h.uniform_bound_self_adjoint_integral_matrix _ _).symm
theorem ske_100 (h' : AuxiliaryHypotheses L S e') (d : e ≠ e') : e * e' = 0 := by
  have k : ∀ {e e'}, AuxiliaryHypotheses L S e → AuxiliaryHypotheses L S e' → ∀ x, e *ᵥ x = x → e' *ᵥ x = x → x ≠ 0 → ∀ b, e' *ᵥ e *ᵥ b = e *ᵥ b :=
    fun h h' x u v z => h.min (LinearMap.eqLocus (mulVecLin _) LinearMap.id) (fun a w b t _ => h'.eval_eq_zero_of_mapped_theta_vanishing a w b t) x v u z
  refine ext_iff_mulVec.2 fun a => (mulVec_mulVec _ _ _).symm.trans ((h.eq_zero_of_fixed_commutator_vanishes s (h.eval_product_coeff_relation _) fun b u => by_contra fun z => d
    (ext_iff_mulVec.2 fun v => s.ext fun w => ?_)).trans (zero_mulVec a).symm)
  have u1 := h.eval_eq_zero_of_mapped_theta_vanishing _ (h'.le a) b u
  rw [exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, neg_eq_zero, ← exists_integral_commutator_expansion, ← h.arithmeticAction_1 s (s.sub _ (h'.le a)) u] at z
  have mem_subfield_of_algebraic_sequence : e' *ᵥ exists_integral_commutator_expansion L (e' *ᵥ a) b = exists_integral_commutator_expansion L (e' *ᵥ a) b := by
    rw [exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap, mulVec_neg, h'.eval_eq_zero_of_mapped_theta_vanishing b (u ▸ h.le b) _ (h'.eval_product_coeff_relation a)]
  rw [← k h h' _ u1 mem_subfield_of_algebraic_sequence z, h'.uniform_bound_self_adjoint_integral_matrix, h.uniform_bound_self_adjoint_integral_matrix, k h' h _ mem_subfield_of_algebraic_sequence u1 z, h'.uniform_bound_self_adjoint_integral_matrix]
end AuxiliaryHypotheses
theorem proj {M : Submodule ℂ (complex_coordinate_condition n ℂ)} (h : ∀ w ∈ M, (∀ x ∈ M, killing_pairing_ne_zero L w x = 0) → w = 0) :
    ∃ e : transform_compatible n ℂ, e * e = e ∧ (∀ a b, killing_pairing_ne_zero L (e *ᵥ a) b = killing_pairing_ne_zero L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = M := by
  choose f f1 f2 using exists_orthogonal_projection_1 M h
  simp only [sub_dotProduct, sub_eq_zero] at f2
  have u : ∀ z, ∀ v ∈ M, (∀ x ∈ M, killing_pairing_ne_zero L z x = killing_pairing_ne_zero L v x) → f z = v := fun z v m k => sub_eq_zero.1 (h _ (sub_mem (f1 z) m)
    fun x w => (sub_dotProduct _ _ _).trans (sub_eq_zero.2 ((f2 z x w).symm.trans (k x w))))
  have l : IsLinearMap ℂ f := ⟨fun a b => u _ _ (add_mem (f1 a) (f1 b)) fun x w => by simp only [add_dotProduct, ← f2 _ x w],
    fun c a => u _ _ (M.smul_mem c (f1 a)) fun x w => by simp only [smul_dotProduct, ← f2 _ x w]⟩
  have e : ∀ z, LinearMap.toMatrix' (l.mk' f) *ᵥ z = f z := LinearMap.toMatrix'_mulVec _
  refine ⟨LinearMap.toMatrix' (l.mk' f), ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, e, e, u _ _ (f1 z) fun _ _ => rfl],
    fun a b => ?_, le_antisymm (fun _ ⟨z, w⟩ => ((e z).symm.trans w) ▸ f1 z) fun z w => ⟨z, (e z).trans (u _ _ w fun _ _ => rfl)⟩⟩
  rw [e, e, killing_pairing_ne_zero, killing_pairing_ne_zero, f2 a _ (f1 b), scaled_pairing_comm, f2 b _ (f1 a), scaled_pairing_comm]
theorem InvariantLieSubalgebra.exists_approx_of_decomposition_invariant (s : InvariantLieSubalgebra L S) : ∃ T : Finset (transform_compatible n ℂ), T.card ≤ n ∧ (∀ e, e ∈ T ↔ AuxiliaryHypotheses L S e) ∧ ∀ a ∈ S, ∑ e ∈ T, e *ᵥ a = a := by
  choose x x1 deformed_anticommutator using fun e : {e | AuxiliaryHypotheses L S e} => e.2.ex
  have li : LinearIndependent ℂ x := linearIndependent_iff'.2 fun t g z i u => by
    have := congrArg i.1.mulVecLin z
    rw [map_sum, Finset.sum_eq_single_of_mem i u fun j _ d => by rw [map_smul, mulVecLin_apply, ← x1, mulVec_mulVec,
      i.2.ske_100 s j.2 (Subtype.coe_ne_coe.2 d.symm), zero_mulVec, smul_zero], map_smul, mulVecLin_apply, x1, map_zero] at this
    exact (smul_eq_zero.1 this).resolve_right (deformed_anticommutator i)
  haveI := li.finite
  haveI := Fintype.ofFinite {e | AuxiliaryHypotheses L S e}
  have mt : ∀ e, e ∈ {e | AuxiliaryHypotheses L S e}.toFinset ↔ AuxiliaryHypotheses L S e := fun _ => Set.mem_toFinset
  refine ⟨{e | AuxiliaryHypotheses L S e}.toFinset, (Set.toFinset_card _).trans_le (li.fintype_card_le_finrank.trans_eq (by simp)),
    mt, fun a u => sub_eq_zero.1 (by_contra fun z => ?_)⟩
  obtain ⟨M, l, m⟩ := exists_minimal_le_of_wellFoundedLT (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ S ∧ ∀ a ∈ S, ∀ b ∈ V, exists_integral_commutator_expansion L a b ∈ V)
    (S ⊓ ⨅ e : {e | AuxiliaryHypotheses L S e}, LinearMap.ker e.1.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨_, ⟨sub_mem (sum_mem fun e v =>
      ((mt e).1 v).le a) u, (Submodule.mem_iInf _).2 fun e => by
        rw [LinearMap.mem_ker, map_sub, map_sum, Finset.sum_eq_single_of_mem e.1 (Set.mem_toFinset.2 e.2) fun j v d => by
          rw [mulVecLin_apply, mulVec_mulVec, e.2.ske_100 s ((mt j).1 v) d.symm, zero_mulVec]]
        exact sub_eq_zero.2 (e.2.eval_product_coeff_relation a)⟩, z⟩, inf_le_left, fun a u b v => ⟨s.sub a u b v.1, (Submodule.mem_iInf _).2 fun e =>
      (e.2.commute_local_parameter_pow s (s.sub a u) b).trans ((congrArg _ ((Submodule.mem_iInf _).1 v.2 e)).trans (mulVec_zero _))⟩⟩
  obtain ⟨e, e1, e2, rfl⟩ := proj (s.eq_zero_of_killing_orthogonal_1 m.1.2.1 m.1.2.2)
  have f := (range_condition_iff_auxiliary e1 e2).1 m
  exact deformed_anticommutator ⟨e, f⟩ ((x1 _).symm.trans ((Submodule.mem_iInf _).1 (l ⟨_, x1 ⟨e, f⟩⟩).2 ⟨e, f⟩))

section
variable (σ : ℂ ≃+* ℂ)
theorem theta_data_image {m : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : complex_coordinate_condition n ℂ) : σ ∘ (A *ᵥ x) = A.map σ *ᵥ σ ∘ x :=
  funext fun i => (σ : ℂ →+* ℂ).map_mulVec A x i
theorem complexify_fixed_by_automorphism {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : (com_124 A).map σ = com_124 A := Matrix.ext fun _ _ => map_ratCast σ _
theorem forall_of_comp_automorphism {P : complex_coordinate_condition n ℂ → Prop} (h : ∀ x, P (σ ∘ x)) (x : complex_coordinate_condition n ℂ) : P x := equiv_comp_symm_coordinates σ x ▸ h _
theorem killing_pairing_map_aut (a b : complex_coordinate_condition n ℂ) : killing_pairing_ne_zero L (σ ∘ a) (σ ∘ b) = σ (killing_pairing_ne_zero L a b) := by simp [scaled_mul_mem_filtration, mulVec, dotProduct]
theorem galois_comp_mem_root_set {W : RootCorootAxioms n} (h : x ∈ exists_uniform_bound_of_small_sq_integral W) : σ ∘ x ∈ exists_uniform_bound_of_small_sq_integral W :=
  mem_cell_iff_scaled_bounds.2 fun φ => mem_cell_iff_scaled_bounds.1 h (φ.comp σ.toRingHom.toRatAlgHom.toLinearMap)
theorem AuxiliaryHypotheses.map (h : AuxiliaryHypotheses L S e) (c : ∀ τ : ℂ ≃+* ℂ, ∀ a ∈ S, τ ∘ a ∈ S) : AuxiliaryHypotheses L S (e.map σ) :=
  have i : ∀ {a b : complex_coordinate_condition n ℂ}, σ ∘ a = σ ∘ b → a = b := fun u => σ.injective.comp_left u
  have c' : ∀ a, σ ∘ a ∈ S → a ∈ S := fun a u => equiv_comp_symm_coordinates σ.symm a ▸ c σ.symm _ u
  ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) h.id), forall_of_comp_automorphism σ fun a => forall_of_comp_automorphism σ fun b => by
    rw [← theta_data_image, ← theta_data_image, killing_pairing_map_aut, killing_pairing_map_aut, h.uniform_bound_self_adjoint_integral_matrix], fun z => h.ne (Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ z i j)),
    forall_of_comp_automorphism σ fun a => theta_data_image σ e a ▸ c σ _ (h.le a), forall_of_comp_automorphism σ fun a u => forall_of_comp_automorphism σ fun b v => by
      rw [exists_integral_commutator_expansion, ← comp_ad_mul_vec, ← theta_data_image, h.eval_eq_zero_of_mapped_theta_vanishing a (c' a u) b (i ((theta_data_image σ e b).trans v))],
    fun W w => forall_of_comp_automorphism σ fun x u v d => forall_of_comp_automorphism σ fun b => theta_data_image σ e b ▸ h.min (W.comap (⟨⟨(σ ∘ ·), fun _ _ => funext fun _ =>
      map_add σ _ _⟩, combine_theta_smul σ⟩ : complex_coordinate_condition n ℂ →ₛₗ[(σ : ℂ →+* ℂ)] complex_coordinate_condition n ℂ)) (fun a u b v t => show σ ∘ _ ∈ W from Set.mem_of_eq_of_mem (comp_ad_mul_vec σ a b)
        (w _ (c σ a u) _ v ((theta_data_image σ e b).symm.trans (congrArg _ t)))) x u (i ((theta_data_image σ e x).trans v))
          (fun z => d (by rw [z]; exact funext fun _ => map_zero σ)) b⟩
end

theorem linear_map_mem_of_span {W : RootCorootAxioms n} : exists_uniform_bound_of_small_sq_integral W ≤ S ↔ ∀ a ∈ W, rational_to_complex_linear n a ∈ S :=
  Submodule.span_le.trans (Set.image_subset_iff.trans (forall₂_congr fun a _ => by rw [rational_coordinate_eq_block]; rfl))
theorem ex_mem_closed_unit_ball {W : RootCorootAxioms n} {a : complex_coordinate_condition n ℚ} (h : a ∈ W) : rational_to_complex_linear n a ∈ exists_uniform_bound_of_small_sq_integral W := linear_map_mem_of_span.1 le_rfl a h
theorem complexify_quadratic_matrix_mul_vec {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : complex_coordinate_condition n ℚ) : com_124 A *ᵥ rational_to_complex_linear n a = rational_to_complex_linear m (A *ᵥ a) :=
  funext fun i => ((Rat.castHom ℂ).map_mulVec A a i).symm
theorem mul_vec_mem_of_span {m : ℕ} {W : RootCorootAxioms n} {A : Matrix (Fin m) (Fin n) ℂ} {V : Submodule ℂ (complex_coordinate_condition m ℂ)} (h : ∀ a ∈ W, A *ᵥ rational_to_complex_linear n a ∈ V) :
    ∀ a ∈ exists_uniform_bound_of_small_sq_integral W, A *ᵥ a ∈ V := (linear_map_mem_of_span (S := V.comap A.mulVecLin)).2 h
theorem commutator_mem_scalar_extension {W : RootCorootAxioms n} (h : ∀ a ∈ W, exists_integral_commutator_expansion L (rational_to_complex_linear n a) b ∈ S) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral W, exists_integral_commutator_expansion L a b ∈ S := fun a u => by
  rw [exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap]
  exact neg_mem (mul_vec_mem_of_span (fun a v => by rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (h a v)) a u)
theorem commutator_mem_of_ad_mem {V W W' : RootCorootAxioms n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b ∈ W') : ∀ a ∈ exists_uniform_bound_of_small_sq_integral V, ∀ b ∈ exists_uniform_bound_of_small_sq_integral W, exists_integral_commutator_expansion L a b ∈ exists_uniform_bound_of_small_sq_integral W' :=
  fun a u b v => commutator_mem_scalar_extension (fun a u => mul_vec_mem_of_span (fun b v => complexify_ad_mul_vec_2 a b ▸ ex_mem_closed_unit_ball (h a u b v)) b v) a u
theorem block_mem_of_residue {W : RootCorootAxioms n} {y : complex_coordinate_condition n ℝ} (h : y ∈ derivation_residue_set W) : block_mem_lie_algebra_iff y ∈ exists_uniform_bound_of_small_sq_integral W :=
  mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 h (φ.comp (ofRealCLM.toLinearMap.restrictScalars ℚ))
variable {D D' : IsHypersurfacePresentation} {U W : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ}
open scoped ComplexOrder in
theorem invariant_lie_subalgebra_of_derivation (h : D.lie_subspace_compatible W y) (d : W ≤ D.aev_100 W) : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral W) := by
  have p := local_approximation_bound.mem_homogeneous_system h.1
  have t : affine_map_intertwines D.L (block_mem_lie_algebra_iff y) = (affine_map_intertwines D.L y).map ofReal := by
    rw [affine_map_intertwines, affine_map_intertwines, ad_complexification]
    ext i j
    simp [sq, mul_apply, one_apply, apply_ite ofReal]
  have u : ∀ a, starRingAut ∘ (affine_map_intertwines D.L (block_mem_lie_algebra_iff y) *ᵥ a) = affine_map_intertwines D.L (block_mem_lie_algebra_iff y) *ᵥ starRingAut ∘ a := fun a => by
    rw [theta_data_image, t]
    exact congrArg (· *ᵥ _) (Matrix.ext fun _ _ => conj_ofReal _)
  refine ⟨commutator_mem_of_ad_mem h.2.1, fun x k => (linear_map_mem_of_span (S := LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℂ) x))).2 ?_ |>.trans' le_rfl |> fun l a m =>
    (toBilin'_apply' _ _ _).symm.trans (l m), fun a => affine_map_intertwines D.L (block_mem_lie_algebra_iff y) *ᵥ starRingAut ∘ a, fun a b => ?_,
    fun a m => mul_vec_mem_of_span (fun b v => ?_) _ (galois_comp_mem_root_set _ m), fun a k => by_contra fun z => ?_⟩
  · refine fun a m => (Submodule.span_le (p := ((LinearMap.ker (toBilin' (scaled_mul_mem_filtration D.L ℂ) x)).restrictScalars ℚ).comap (rational_to_complex_linear D.n))).2 ?_ (d m)
    rintro _ ⟨a, u, b, -, rfl⟩
    refine (toBilin'_apply' _ _ _).trans ?_
    rw [complexify_ad_mul_vec_2, ← neg_eq_zero, ← ad_skew_adjoint, show _ *ᵥ x = 0 from k _ (ex_mem_closed_unit_ball u), zero_dotProduct]
  · beta_reduce
    rw [exists_integral_commutator_expansion, comp_ad_mul_vec, u, (parabolic_lie_automorphism_affine (ad_cube_eq_neg p)).exists_integral_commutator_expansion, mulVec_mulVec _ (affine_map_intertwines D.L (block_mem_lie_algebra_iff y)), intertwiner_mul_self (ad_cube_eq_neg p), one_mulVec]
    exact congrArg _ (star_star b)
  · rw [t, rational_coordinate_eq_block, ← complexify_mul_vec_1]
    exact block_mem_of_residue (local_approximation_bound.mul_vec_mem_residue_set h (rational_cast_mem_real_span v))
  · refine ((constant_coeff_pos_of_quadratic p.2).dotProduct_mulVec_pos (star_ne_zero.2 z)).ne' ?_
    rw [star_star, ← neg_zero, ← k, killing_pairing_ne_zero, mulVec_mulVec, t, complex_filtration_equals_real_image, ← dotProduct_neg, ← neg_mulVec]
    exact congrArg (a ⬝ᵥ · *ᵥ _) (Matrix.ext fun i j => by simp [affine_map_intertwines, mul_apply])
theorem matrix_condition_iff_auxiliary {e : transform_compatible D.n ℂ} : padic_presentation_condition D U e ↔ AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) e := by
  have : (fun V : Submodule ℂ _ => V ≠ ⊥ ∧ V ≤ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) ∧ ∀ a ∈ map_aeval_eq_zero_of_ker_le D U, ∀ b ∈ V, com_124 (ad D.L ℚ a) *ᵥ b ∈ V) =
      fun V => V ≠ ⊥ ∧ V ≤ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) ∧ ∀ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), ∀ b ∈ V, exists_integral_commutator_expansion D.L a b ∈ V := funext fun V => propext
    (and_congr_right' (and_congr_right' ⟨fun h a u b v => commutator_mem_scalar_extension (fun a u => by rw [exists_integral_commutator_expansion, ad_complexification_1]; exact h a u b v) a u,
      fun h a u b v => by have := h _ (ex_mem_closed_unit_ball u) b v; rwa [exists_integral_commutator_expansion, ad_complexification_1] at this⟩))
  rw [padic_presentation_condition, this, adjoint_iff_pairing_eq]
  exact ⟨fun h => (range_condition_iff_auxiliary h.1 h.2.1).1 h.2.2, fun h => ⟨h.id, h.uniform_bound_self_adjoint_integral_matrix, (range_condition_iff_auxiliary h.id h.uniform_bound_self_adjoint_integral_matrix).2 h⟩⟩
theorem chart_bound_le_of_column_choice {V : RootCorootAxioms D.n} : map_aeval_eq_zero_of_ker_le D U ≤ V ↔ ∀ ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ, ∀ a ∈ U, ω *ᵥ a ∈ V :=
  Submodule.span_le.trans ⟨fun h ω u a v => h ⟨ω, chain_matrix_conditions_iff_descends.1 u, a, v, rfl⟩, fun h _ ⟨ω, u, a, v, e⟩ => e ▸ h ω (chain_matrix_conditions_iff_descends.2 u) a v⟩
theorem le_linearized_chart : U ≤ map_aeval_eq_zero_of_ker_le D U := fun a u => one_mulVec a ▸ chart_bound_le_of_column_choice.1 le_rfl 1 (one_mem _) a u
theorem mul_vec_mem_linearized_chart {ω : transform_compatible D.n ℚ} (h : ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ) : ∀ a ∈ map_aeval_eq_zero_of_ker_le D U, ω *ᵥ a ∈ map_aeval_eq_zero_of_ker_le D U :=
  (chart_bound_le_of_column_choice (V := (map_aeval_eq_zero_of_ker_le D U).comap ω.mulVecLin)).2 fun ω' u a v => show ω *ᵥ _ ∈ map_aeval_eq_zero_of_ker_le D U from Set.mem_of_eq_of_mem (mulVec_mulVec _ _ _)
    (chart_bound_le_of_column_choice.1 le_rfl _ (mul_mem h u) a v)
theorem adjoint_mem_linearized_chart {a : complex_coordinate_condition D.n ℚ} (h : ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ map_aeval_eq_zero_of_ker_le D W) : ∀ b ∈ map_aeval_eq_zero_of_ker_le D U, ad D.L ℚ a *ᵥ b ∈ map_aeval_eq_zero_of_ker_le D W :=
  (chart_bound_le_of_column_choice (V := (map_aeval_eq_zero_of_ker_le D W).comap (ad D.L ℚ a).mulVecLin)).2 fun ω u b v => show ad D.L ℚ a *ᵥ ω *ᵥ b ∈ map_aeval_eq_zero_of_ker_le D W from Set.mem_of_eq_of_mem (by
    rw [mulVec_mulVec, ← chain_matrix_conditions_iff_descends.1 u, mulVec_mulVec]) (mul_vec_mem_linearized_chart u _ (h b v))
theorem lie_compatible_iff_le_normalizer : D.lie_subspace_compatible U y ↔ y ∈ D.X ∧ D.Sub U ∧ ∀ φ : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ U, ad D.L ℚ (φ ∘ y) *ᵥ x ∈ U := by
  simp only [IsHypersurfacePresentation.lie_subspace_compatible, mem_real_span_of_rational_duals, linear_map_ad_mul_vec]
  exact and_congr_right' (and_congr_right' ⟨fun h φ x u => h x u φ, fun h x u φ => h φ x u⟩)
theorem lie_compatible_chart (h : D.lie_subspace_compatible U y) : D.lie_subspace_compatible (map_aeval_eq_zero_of_ker_le D U) y := lie_compatible_iff_le_normalizer.2 ⟨h.1, fun a u => adjoint_mem_linearized_chart fun b v => by
  rw [ad_mul_vec_eq_neg_swap]
  exact neg_mem (adjoint_mem_linearized_chart (fun a u => le_linearized_chart (h.2.1 b v a u)) a u), fun φ => adjoint_mem_linearized_chart fun b v => le_linearized_chart ((lie_compatible_iff_le_normalizer.1 h).2.2 φ b v)⟩
theorem ultrafilter_bounded_linearized_chart (h : D.ultrafilter_bounded U y) : D.ultrafilter_bounded (map_aeval_eq_zero_of_ker_le D U) y := by
  refine ⟨lie_compatible_chart h.1, fun V s l => chart_bound_le_of_column_choice.2 fun ω u a v => (Submodule.mem_iInf _).1 (h.2 (⨅ ω : eval_two_relation_of_algebraic_coefficients D.L ℚ, V.comap ω.1.mulVecLin) (fun a u b v =>
      (Submodule.mem_iInf _).2 fun ω => ?_) (fun w m => mem_real_span_of_rational_duals.2 fun φ => (Submodule.mem_iInf _).2 fun ω =>
        mem_real_span_of_rational_duals.1 (mem_residue_set_comap.2 (l ⟨?_, ?_⟩)) φ) v) ⟨ω, u⟩⟩
  · rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, ← ad_rat_cast ω.2, ← one_mulVec b]
    exact s _ ((Submodule.mem_iInf _).1 u ω) _ ((Submodule.mem_iInf _).1 v 1)
  · exact mem_residue_set_comap.1 (derivation_residue_set_le_iff.2 (chart_bound_le_of_column_choice.1 le_rfl _ ω.2) m.1)
  · obtain ⟨z, rfl⟩ := m.2
    exact ⟨exists_positive_trace_ratio ω.1 *ᵥ z, (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ z) (chain_matrix_conditions_iff_descends.1 (special_dimension_map_mem ω.2) y).symm).trans (mulVec_mulVec _ _ _).symm)⟩
theorem invariant_lie_subalgebra_of_reduction (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (h : D.ultrafilter_bounded U y) : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) :=
  invariant_lie_subalgebra_of_derivation (ultrafilter_bounded_linearized_chart h).1 ((lie_normalizer_reduction_1 D _ y).2 (ultrafilter_bounded_linearized_chart h)).2.1.ge
theorem complexified_image_mem_chart {ω : transform_compatible D.n ℚ} (h : ω ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U), com_124 ω *ᵥ a ∈ exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) :=
  mul_vec_mem_of_span fun a u => complexify_quadratic_matrix_mul_vec ω a ▸ ex_mem_closed_unit_ball (mul_vec_mem_linearized_chart h a u)
theorem AuxiliaryHypotheses.exists_theta_mem_mul_with_smul_identity {e : transform_compatible D.n ℂ} (h : AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) e) (s : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U))) (b : complex_coordinate_condition D.n ℂ) :
    ∃ a ∈ exists_uniform_bound_of_small_sq_integral U, e *ᵥ a = e *ᵥ b := by
  refine h.eval_product_coeff_relation b ▸ mul_vec_mem_of_span (V := (exists_uniform_bound_of_small_sq_integral U).map e.mulVecLin) ((chart_bound_le_of_column_choice (V := ((((exists_uniform_bound_of_small_sq_integral U).map e.mulVecLin).comap e.mulVecLin).restrictScalars
    ℚ).comap (rational_to_complex_linear D.n))).2 fun ω u a v => ?_) _ (h.le b)
  obtain ⟨z, -, w⟩ := h.exists_common_valuation_denominator s (ω := com_124 ω) (special_dimension_map_mem u) (complexified_image_mem_chart u)
  exact ⟨z • rational_to_complex_linear D.n a, Submodule.smul_mem _ _ (ex_mem_closed_unit_ball v), show e *ᵥ _ = e *ᵥ _ by
    rw [← complexify_quadratic_matrix_mul_vec, mulVec_mulVec, w, smul_mulVec, mulVec_smul]⟩
theorem exists_local_bound_of_lie_factor_iso (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) {U' : RootCorootAxioms D'.n} {y' β e e'} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} (h : D.ultrafilter_bounded U y) (h' : D'.ultrafilter_bounded U' y')
    (t : LieFactorIsomorphism ψ U U' β e e') (q : ℕ) : ∃ N, chart_valuation_level_condition ψ q N := by
  obtain ⟨T, -, a1, -⟩ := (invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h).exists_approx_of_decomposition_invariant
  obtain ⟨T', -, a2, -⟩ := (invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h').exists_approx_of_decomposition_invariant
  have fin : (⋃ e ∈ T, ⋃ e' ∈ T', {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ | ψ * e = ψ ∧
      ∀ a ∈ exists_uniform_bound_of_small_sq_integral U, ψ *ᵥ a = e' *ᵥ com_124 β *ᵥ a}).Finite :=
    T.finite_toSet.biUnion fun e u => T'.finite_toSet.biUnion fun e' _ => Set.Subsingleton.finite fun ψ v ψ' w =>
      ext_iff_mulVec.2 fun b => by
        obtain ⟨a, m, k⟩ := ((a1 e).1 u).exists_theta_mem_mul_with_smul_identity (invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 h) b
        rw [← v.1, ← w.1, ← mulVec_mulVec, ← mulVec_mulVec, ← k, mulVec_mulVec, mulVec_mulVec, v.1, w.1, v.2 a m, w.2 a m]
  have al : ∀ p : Fin D'.n × Fin D.n, ∃ d : ℤ, d ≠ 0 ∧ IsIntegral ℤ (d • ψ p.1 p.2) := fun p => by
    refine ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((SiegelGeometry.F.height_bound_reduction SiegelGeometry.F.siegel_zilber_pink_height_bound_1 (⊥ : IntermediateField ℚ ℂ).toSubfield (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        ((fin.image fun ψ => ψ p.1 p.2).countable.mono ?_)))).isAlgebraic).exists_integral_multiple
    rintro _ ⟨σ, -, rfl⟩
    refine ⟨ψ.map σ, Set.mem_biUnion ((a1 _).2 ((matrix_condition_iff_auxiliary.1 t.fac.1).map σ fun τ _ => galois_comp_mem_root_set τ)) (Set.mem_biUnion ((a2 _).2
      ((matrix_condition_iff_auxiliary.1 t.fac.2).map σ fun τ _ => galois_comp_mem_root_set τ)) ⟨(Matrix.map_mul (f := σ)).symm.trans (congrArg (·.map σ) t.psi.1),
        forall_of_comp_automorphism σ fun a m => ?_⟩), rfl⟩
    rw [← complexify_fixed_by_automorphism σ, ← theta_data_image, ← theta_data_image, ← theta_data_image, t.psi.2 a (equiv_comp_symm_coordinates σ.symm a ▸ galois_comp_mem_root_set σ.symm m)]
  choose d d0 d1 using al
  refine ⟨(∏ p, d p).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), 0, fun i j => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ (i, j)))
  have := (d1 (i, j)).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this

end finite_scale_index.indexed_polynomial_row.R
