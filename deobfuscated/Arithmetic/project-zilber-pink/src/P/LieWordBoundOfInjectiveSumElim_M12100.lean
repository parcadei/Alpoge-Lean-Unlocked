import P.NumberFieldValuationConditionHolds_M39409
import P.PolynomialMethodsValuationExtensionPri_M72662
import P.DefinableCoordinateBounds_M41969
import P.ExistsMonicDivisionDegreeBound_M25418

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PolynomialMethods.K.R
open MvPolynomial Matrix Function AckermannBounds_1 P
abbrev Alg_100 := algebraicClosure ℚ ℂ
variable {R n i j k : ℕ} {α β γ σ τ : Type} [WeightedAutomorphyFactor ℂ α] [WeightedAutomorphyFactor ℂ β] [WeightedAutomorphyFactor ℂ γ]
instance {b : ContainsSpecialLinear_1 R} : ProductCoordinateModel period_point_functional (coordinate_row_pairing b) := estimate_le_of_index_le.number_field_valuation_condition_holds_6.coordinate_row_pairing b
theorem weighted_polynomial_submodule_of_lattice_pairs (i j R : ℕ) : A i (A j R) = A (j + i) R := add_comm i j ▸ (iterate_add_apply _ i j R).symm
theorem le_growth_of_le (j : ℕ) (h : n ≤ R) : n ≤ A j R := h.trans (id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R)
theorem index_monotonicity (h : i ≤ j := by omega) : A i R ≤ A j R := monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
instance scale_dominates_iterated_bound {b : ContainsSpecialLinear_1 R} [h : ScaleDominates (coordinate_row_pairing b) n j] : ScaleDominates (coordinate_row_pairing b) (A k n) (j + k) := ⟨((ack_mono_right 6).iterate k h.le).trans_eq (weighted_polynomial_submodule_of_lattice_pairs k j R)⟩
theorem dimension_le_of_card_le [Fintype σ] (h : Fintype.card σ ≤ n) : smooth_transition_chain_rule ℂ (σ → ℂ) ≤ n := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le h
instance : Countable Alg_100 := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h
theorem algebraic_of_dependent_1 {z : ℂ} (h : is_dependent_over_set n z) : z ∈ Alg_100 :=
  let ⟨P, a, _, _, e⟩ := h; mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, a, e⟩)
theorem zero_free_polydisc_of_coeff_dependent {Q : MvPolynomial σ Alg_100} : ZeroFreePolydisc n (map (algebraMap Alg_100 ℂ) Q) ↔ ZeroFreePolydisc n Q :=
  and_congr (by rw [totalDegree, support_map_of_injective _ (algebraMap Alg_100 ℂ).injective]; rfl)
    (forall_congr' fun m => by rw [coeff_map]; exact ⟨dependent_of_injective_map _, dependent_map _⟩)
theorem lift {P : MvPolynomial σ ℂ} (h : ZeroFreePolydisc n P) : ∃ Q : MvPolynomial σ Alg_100, ZeroFreePolydisc n Q ∧ map (algebraMap Alg_100 ℂ) Q = P := by
  obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap Alg_100 ℂ).2 fun x (m : x ∈ P.coeffs) =>
    let ⟨ν, _, e⟩ := mem_coeffs_iff.1 m; ⟨⟨_, algebraic_of_dependent_1 (h.2 ν)⟩, e.symm⟩
  exact ⟨Q, zero_free_polydisc_of_coeff_dependent.1 h, rfl⟩
theorem zero_free_polydisc_rename_2 {K : Type} [CommRing K] {P : MvPolynomial σ K} {f : σ → τ} (e : Injective f) (h : ZeroFreePolydisc n P) : ZeroFreePolydisc n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ zero_is_dependent (projective_scaling_pos (h.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m z
      exact coeff_rename_mapDomain f e P u ▸ h.2 u⟩
theorem arithmetic_projector_mono_1 {a : α} {c : β} (h : ArithmeticProjectorData ℂ n a c) (l : n ≤ R) : ArithmeticProjectorData ℂ R a c := fun x => (h x).imp fun _ q => ⟨closed_projective_embedding_mono q.1 l, q.2⟩
theorem lie_102 (a : α) : {c : β | ArithmeticProjectorData ℂ n a c}.Countable := by
  have u : ∀ P : MvPolynomial (WeightedAutomorphyFactor.ι ℂ (α × ℂ)) ℂ, ∃ p : Polynomial ℂ, ∀ t, p.eval t = ev (a, t) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C c, fun t => Polynomial.eval_C.trans (eval_C c).symm⟩
    | add p q x y => exact x.elim fun x e => y.elim fun y e' => ⟨x + y, fun t => by rw [Polynomial.eval_add, e, e']; exact (map_add _ _ _).symm⟩
    | mul_X p l x => exact x.elim fun x e => ⟨x * Sum.elim (fun l => .C (WeightedAutomorphyFactor.e a l)) (fun _ => .X) l, fun t => by
        rw [Polynomial.eval_mul, e, ev, ev, map_mul, eval_X]
        exact congrArg _ (l.rec (fun _ => Polynomial.eval_C) fun _ => Polynomial.eval_X)⟩
  choose p e using u
  have : Countable (MvPolynomial (WeightedAutomorphyFactor.ι ℂ (α × ℂ)) Alg_100) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  refine ((Set.countable_univ_pi fun _ => Set.countable_iUnion fun Q => ((p (map (algebraMap Alg_100 ℂ) Q)).rootSet_finite ℂ).countable).preimage
    (WeightedAutomorphyFactor.e (K := ℂ) (α := β)).injective).mono fun c h => Set.mem_univ_pi.2 fun x => ?_
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  exact Set.mem_iUnion.2 ⟨Q, Polynomial.mem_rootSet.2 ⟨fun q => o (by rw [← e, q, Polynomial.eval_zero]), (Polynomial.eval₂_id.trans (e _ _)).trans z⟩⟩
def LieRepresentationData (n : ℕ) {B : Type} [CommRing B] [Algebra Alg_100 B] (a : σ → B) (c : B) : Prop := ∃ p : Polynomial (MvPolynomial σ Alg_100), p.natDegree ≤ n ∧
  (∀ i, ZeroFreePolydisc n (p.coeff i)) ∧ p.eval₂ (aeval a : _ →ₐ[Alg_100] B) c = 0 ∧ p.map (aeval a : _ →ₐ[Alg_100] B).toRingHom ≠ 0
variable [Fintype σ] [Fintype τ]
theorem degree_bound_of_zero_free_polydisc {P : MvPolynomial σ Alg_100} (h : ZeroFreePolydisc n P) : GeneratedDegreeBound ℂ n fun w : σ → ℂ => aeval w P := fun _ =>
  ⟨rename (·, ()) (map (algebraMap Alg_100 ℂ) P), zero_free_polydisc_rename_2 (fun _ _ => congrArg Prod.fst) (zero_free_polydisc_of_coeff_dependent.2 h), fun w =>
    by rw [ev, eval_rename, eval_map]; rfl⟩
variable (b : ContainsSpecialLinear_1 R)
include b
theorem extend_rational_matrix_algebra (j : ℕ) : ContainsSpecialLinear_1 (A j R) := le_growth_of_le j b
theorem bounded_polynomial_evaluation (s : Fintype.card σ ≤ R) {p : Polynomial (MvPolynomial σ Alg_100)} (d : p.natDegree ≤ R) (h : ∀ i, ZeroFreePolydisc R (p.coeff i)) :
    GeneratedDegreeBound ℂ (A 6 R) fun w : (σ → ℂ) × ℂ => p.eval₂ (aeval w.1 : _ →ₐ[Alg_100] ℂ) w.2 := by
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨s⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨d⟩
  have := fun l => (PadicComplexValuation.reindex_bounded_family (s := coordinate_row_pairing b) (degree_bound_of_zero_free_polydisc (h l))).comp
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range, RingHom.coe_coe]
  exact exi_101 (coordinate_row_pairing b) 6
variable (p : smooth_transition_chain_rule ℂ α ≤ R) (q : smooth_transition_chain_rule ℂ β ≤ R)
include p q
theorem bounded_projector_relation : bounded_automorphy_condition (A 9 R) fun x : α × β => ArithmeticProjectorData ℂ R x.1 x.2 := by
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨p⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨q⟩
  have := fun P : {P : MvPolynomial (WeightedAutomorphyFactor.ι ℂ (α × ℂ)) ℂ // ZeroFreePolydisc R P} => (PadicComplexValuation.reindex_bounded_family (s := coordinate_row_pairing b) (show GeneratedDegreeBound ℂ R fun x : α × ℂ => ev x P.1 from fun _ => ⟨_, P.2, fun _ => rfl⟩)).comp₂
    (g := fun (a : α) (t : ℂ) => ev (a, t) P.1)
  have := fun l => (PadicComplexValuation.reindex_bounded_family (s := coordinate_row_pairing b) (co (generated_degree_bound_id (K := ℂ) (α := β) (exists_rescaled_parameter_bounds b)) l)).comp
  have : bounded_automorphy_condition (A 9 R) fun x : α × β => ∀ l, ∃ P : {P : MvPolynomial (WeightedAutomorphyFactor.ι ℂ (α × ℂ)) ℂ // ZeroFreePolydisc R P}, ev (x.1, WeightedAutomorphyFactor.e (K := ℂ) x.2 l) P.1 = 0 ∧ ∃ t : ℂ, ¬ ev (x.1, t) P.1 = 0 :=
    quotient_mem_of_not_exceptional (coordinate_row_pairing b) 9
  simpa only [Subtype.exists, exists_prop, ArithmeticProjectorData, ne_eq] using this
theorem exists_bounded_degree_coefficients {S : α × β → Prop} (h : bounded_automorphy_condition (A j R) S) {a c} (m : S (a, c)) : (∃ c', S (a, c') ∧ ArithmeticProjectorData ℂ (A (j + 2) R) a c') ∧
    ({c' | S (a, c')}.Countable → ArithmeticProjectorData ℂ (A (j + 2) R) a c ∧ {c' | S (a, c')}.ncard ≤ A (j + 2) R) :=
  weighted_polynomial_submodule_of_lattice_pairs 2 j R ▸ estimate_le_of_index_le.polynomial_methods_valuation_extension_principle α β _ (extend_rational_matrix_algebra b j) (le_growth_of_le j p) (le_growth_of_le j q) _ h () a c m
theorem projector_data_of_scale_dominance {a : α} {c : β} (h : dependent_automorphy_entries ℂ (A j R) a) (r : ArithmeticProjectorData ℂ (A j R) a c) : dependent_automorphy_entries ℂ (A (j + 1) R) c :=
  weighted_polynomial_submodule_of_lattice_pairs 1 j R ▸ ValuedSubfields_1.weighted_vanishing_transfer.1 α β _ (extend_rational_matrix_algebra b j) (le_growth_of_le j p) (le_growth_of_le j q) a c h r
omit p in
theorem valuation_parameter_of_projector {S : β → Prop} (h : bounded_automorphy_condition (A j R) S) {c} (m : S c) : (∃ c', S c' ∧ dependent_automorphy_entries ℂ (A (j + 5) R) c') ∧
    ({c' | S c'}.Countable → dependent_automorphy_entries ℂ (A (j + 5) R) c) := by
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨q⟩
  have u : smooth_transition_chain_rule ℂ Unit ≤ R := o097893 (coordinate_row_pairing b) _ 0
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) h).comp
  have := exists_bounded_degree_coefficients b u q (j := j + 2) (S := fun x : Unit × β => S x.2) (quotient_mem_of_not_exceptional (coordinate_row_pairing b) _) (a := ()) m
  exact ⟨this.1.imp fun _ r => ⟨r.1, projector_data_of_scale_dominance b u q nofun r.2⟩, fun r => projector_data_of_scale_dominance b u q nofun (this.2 r).1⟩
variable (r : smooth_transition_chain_rule ℂ γ ≤ R) {a : α} {c : β} {d : γ}
include r
theorem projector_of_countable_fibers {S : (α × β) × γ → Prop} (h : bounded_automorphy_condition (A 12 R) S) (u : ArithmeticProjectorData ℂ R a c) (m : S ((a, c), d)) (f : ∀ c', {d' | S ((a, c'), d')}.Countable) :
    ArithmeticProjectorData ℂ (A 18 R) a d := by
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨p⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨q⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨r⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) h).comp _ (fun x : (α × γ) × β => ((x.1.1, x.2), x.1.2)) _ (h' := .mk' (h := .mk'))
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) (bounded_projector_relation b p q)).comp₂ (S := fun _ (a : α) (c : β) => ArithmeticProjectorData ℂ R a c)
  exact ((exists_bounded_degree_coefficients b p r (j := 16) (S := fun x => ∃ c' : β, ArithmeticProjectorData ℂ R x.1 c' ∧ S ((x.1, c'), x.2)) (quotient_mem_of_not_exceptional (coordinate_row_pairing b) 16) ⟨c, u, m⟩).2
    (((lie_102 a).biUnion fun c' _ => f c').mono fun _ ⟨c', x, y⟩ => Set.mem_biUnion x y)).1
theorem projector_data_fst (u : ArithmeticProjectorData ℂ R a c) (v : ArithmeticProjectorData ℂ R (a, c) d) : ArithmeticProjectorData ℂ (A 18 R) a d :=
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨p⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨q⟩
  projector_of_countable_fibers b p q r (expression_bound_condition_mono (bounded_projector_relation (extend_rational_matrix_algebra b 1) (o097893 (coordinate_row_pairing b) _ 1) (le_growth_of_le 1 r)) ((weighted_polynomial_submodule_of_lattice_pairs 9 1 R).trans_le index_monotonicity)) u (arithmetic_projector_mono_1 v (le_growth_of_le 1 le_rfl)) fun _ => lie_102 _
theorem arithmetic_projector_transport {f : α × β → γ} (h : GeneratedDegreeBound ℂ (A 8 R) f) (u : ArithmeticProjectorData ℂ R a c) : ArithmeticProjectorData ℂ (A 18 R) a (f (a, c)) := by
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨p⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨q⟩
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨r⟩
  have := (PadicComplexValuation.reindex_bounded_family (s := coordinate_row_pairing b) h).comp
  exact projector_of_countable_fibers b p q r (S := fun x => x.2 = f x.1) (quotient_mem_of_not_exceptional (coordinate_row_pairing b) 12) u rfl fun c => Set.countable_singleton (f (a, c))
omit p q r
variable (s : Fintype.card σ ≤ R)
include s
theorem projector_data_of_lie_representation {a : σ → ℂ} {c : ℂ} (h : LieRepresentationData R a c) : ArithmeticProjectorData ℂ (A 11 R) a c := by
  obtain ⟨p, d, q, e, o⟩ := h
  have : ScaleDominates (coordinate_row_pairing b) _ 0 := ⟨s⟩
  have := PadicComplexValuation.reindex_bounded_family (s := coordinate_row_pairing b) (bounded_polynomial_evaluation b s d q)
  exact ((exists_bounded_degree_coefficients b (dimension_le_of_card_le s) (o097893 (coordinate_row_pairing b) _ 0) (j := 9) (S := fun w => p.eval₂ (aeval w.1 : _ →ₐ[Alg_100] ℂ) w.2 = 0) (quotient_mem_of_not_exceptional (coordinate_row_pairing b) _) e).2
    ((Polynomial.finite_setOf_isRoot o).countable.mono fun t z => (Polynomial.eval₂_eq_eval_map _).symm.trans z)).1

end PolynomialMethods.K.R
