module
public import P.TrivialPolynomialReduction_M33264
public import P.OriginMemUnitCone_M18674
public import P.RelativeWeightDifference_M79826
import P.PowUnit_M38715
import P.IntegrableOnPositiveRay_M56139
import P.ExistsBoundAfterMatrixMap_M80787
import P.BasePowMono_M19577

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.FiniteIntegration_2

open Ari_102 ExtendedRiemannHypothesis_1.Sub_100 ExtendedRiemannHypothesis_1.Sub_100.Closed_1

section MatrixNormScaling

variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

theorem monotone_shift_of_le_shift {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftedValuedLattice.shift s a) :
    Monotone fun r : ℝ => ShiftedValuedLattice.shift r a := by
  intro r r' hr
  show ShiftedValuedLattice.shift r a ≤ ShiftedValuedLattice.shift r' a
  have e : ShiftedValuedLattice.shift r' a = ShiftedValuedLattice.shift r (ShiftedValuedLattice.shift (r' - r) a) := by
    rw [← ShiftedValuedLattice.shift_add, show r + (r' - r) = r' by ring]
  rw [e]
  exact (ShiftedValuedLattice.shift r).monotone (ha _ (sub_nonneg.2 hr))

theorem integrable_on_shift_distance {p b c : L} {E : ℝ} (hb : ∀ s, 0 ≤ s → b ≤ ShiftedValuedLattice.shift s b)
    (hcb : c ≤ ShiftedValuedLattice.shift E b)
    (hi : IntegrableOn (fun r => Con_101.rel (ShiftedValuedLattice.shift E p) (ShiftedValuedLattice.shift r c)) (Set.Ioi 0)) :
    IntegrableOn (fun r => Con_101.rel p (ShiftedValuedLattice.shift r b)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => Con_101.rel p (ShiftedValuedLattice.shift r b) :=
      fun r r' hr => Con_101.rel_antitone_right_1 p (monotone_shift_of_le_shift hb hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Con_101.rel_nonneg _ _)]
    calc Con_101.rel p (ShiftedValuedLattice.shift r b)
        = Con_101.rel (ShiftedValuedLattice.shift E p) (ShiftedValuedLattice.shift E (ShiftedValuedLattice.shift r b)) :=
          (ShiftedValuedLattice.relation_shift E _ _).symm
      _ ≤ Con_101.rel (ShiftedValuedLattice.shift E p) (ShiftedValuedLattice.shift r c) := by
          refine Con_101.rel_antitone_right_1 _ ?_
          rw [ShiftedValuedLattice.shift_comm_1]
          exact (ShiftedValuedLattice.shift r).monotone hcb

theorem integrable_on_iterated_shift {p b c : L} {E : ℝ} (hp : ∀ s, 0 ≤ s → p ≤ ShiftedValuedLattice.shift s p)
    (hbc : b ≤ ShiftedValuedLattice.shift E c)
    (hi : IntegrableOn (fun r => Con_101.rel c (ShiftedValuedLattice.shift r (ShiftedValuedLattice.shift (-E) p))) (Set.Ioi 0)) :
    IntegrableOn (fun r => Con_101.rel b (ShiftedValuedLattice.shift r p)) (Set.Ioi 0) := by
  refine MeasureTheory.Integrable.mono' hi ?_ (ae_of_all _ fun r => ?_)
  · have anti : Antitone fun r : ℝ => Con_101.rel b (ShiftedValuedLattice.shift r p) :=
      fun r r' hr => Con_101.rel_antitone_right_1 b (monotone_shift_of_le_shift hp hr)
    exact anti.measurable.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Con_101.rel_nonneg _ _)]
    calc Con_101.rel b (ShiftedValuedLattice.shift r p) ≤ Con_101.rel (ShiftedValuedLattice.shift E c) (ShiftedValuedLattice.shift r p) :=
          Con_101.rel_monotone_left hbc _
      _ = Con_101.rel (ShiftedValuedLattice.shift (-E) (ShiftedValuedLattice.shift E c)) (ShiftedValuedLattice.shift (-E) (ShiftedValuedLattice.shift r p)) :=
          (ShiftedValuedLattice.relation_shift (-E) _ _).symm
      _ = Con_101.rel c (ShiftedValuedLattice.shift r (ShiftedValuedLattice.shift (-E) p)) := by
          rw [ShiftedValuedLattice.shift_neg_shift_1, ShiftedValuedLattice.shift_comm_1]

end MatrixNormScaling

variable {T : Closed_1} {Λ : T.Sub Unit}

theorem origin_mem_unit_cone_1 : T.o ∈ T.C Unit := by
  have h := T.matrix_card_le Unit (T.mem_valuation_subring_of_is_integral_2 Unit)
  rwa [Ari_102.Closed_1.pow_unit_1] at h

theorem shift_val_eq_filtration (E : ℝ) (A : T.L Unit) : (T.shift E Unit A).1 = T.exists_uniform_valuation_bound_of_is_algebraic (-E) A.1 := by
  rw [T.matrix_family_identity (-E) A, neg_neg]

theorem valuation_relation_of_trivial_reduction (h : TrivialPolynomialReduction T Λ) (a b : T.L Unit) :
    Con_101.rel (L := ↥((T.prime_condition_change_point Λ h).L Unit)) a b = Con_101.rel a b := by
  have e1 := CommensurableSublatticeFamily.rel_eq_of_real (N := (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily) (ι := Unit) a b
  have e2 := CommensurableSublatticeFamily.rel_eq_of_real (N := T.toCommensurableSublatticeFamily) (ι := Unit) a b
  exact (ENNReal.ofReal_eq_ofReal_iff (Con_101.rel_nonneg _ _) (Con_101.rel_nonneg _ _)).mp (e1.symm.trans e2)

theorem lattice_shift_identity (h : TrivialPolynomialReduction T Λ) (r : ℝ) (b : T.L Unit) :
    ShiftedValuedLattice.shift (L := ↥(T.L Unit)) r b = ShiftedValuedLattice.shift (L := ↥((T.prime_condition_change_point Λ h).L Unit)) r b :=
  (@id (ShiftedValuedLattice.shift (L := ↥(T.L Unit)) r b = T.shift r Unit b) rfl).trans
    (@id (ShiftedValuedLattice.shift (L := ↥((T.prime_condition_change_point Λ h).L Unit)) r b = T.shift r Unit b) rfl).symm

theorem lattice_relative_value (h : TrivialPolynomialReduction T Λ) (a b : T.L Unit) (r : ℝ) :
    Con_101.rel (L := ↥(T.L Unit)) a (ShiftedValuedLattice.shift (L := ↥(T.L Unit)) r b) =
      Con_101.rel (L := ↥((T.prime_condition_change_point Λ h).L Unit)) a (ShiftedValuedLattice.shift (L := ↥((T.prime_condition_change_point Λ h).L Unit)) r b) :=
  (congrArg (Con_101.rel (L := ↥(T.L Unit)) a) (lattice_shift_identity h r b)).trans
    (valuation_relation_of_trivial_reduction h a (ShiftedValuedLattice.shift (L := ↥((T.prime_condition_change_point Λ h).L Unit)) r b)).symm

theorem pow_le_shift_origin (h : TrivialPolynomialReduction T Λ) {E : ℝ} (hb : T.Bounded_1 Λ E) :
    (⟨Λ.pow Unit, pow_mem_of_trivial_reduction h Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨T.o.pow Unit, T.mem_valuation_subring_of_is_integral_2 Unit⟩ := by
  show Λ.pow Unit ≤ (T.shift E Unit ⟨T.o.pow Unit, T.mem_valuation_subring_of_is_integral_2 Unit⟩).1
  rw [shift_val_eq_filtration]
  show Λ.pow Unit ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) (T.o.pow Unit)
  rw [Ari_102.Closed_1.pow_unit_1, Ari_102.Closed_1.pow_unit_1]
  exact hb.2

theorem origin_le_shift_pow (h : TrivialPolynomialReduction T Λ) {E : ℝ} (hb : T.Bounded_1 Λ E) :
    (⟨T.o.pow Unit, T.mem_valuation_subring_of_is_integral_2 Unit⟩ : T.L Unit) ≤ T.shift E Unit ⟨Λ.pow Unit, pow_mem_of_trivial_reduction h Unit⟩ := by
  show T.o.pow Unit ≤ (T.shift E Unit ⟨Λ.pow Unit, pow_mem_of_trivial_reduction h Unit⟩).1
  rw [shift_val_eq_filtration]
  show T.o.pow Unit ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) (Λ.pow Unit)
  rw [Ari_102.Closed_1.pow_unit_1, Ari_102.Closed_1.pow_unit_1]
  have h_loc_4813 : T.o ∈ T.C Unit := origin_mem_unit_cone_1
  have h_loc_24903 : Λ ∈ T.C Unit := T.matrix_card_le Unit h.1
  have e : T.exists_uniform_valuation_bound_of_is_algebraic (-E) (T.exists_uniform_valuation_bound_of_is_algebraic E T.o) = T.o := by
    rw [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ h_loc_4813, neg_add_cancel, Ari_102.Closed_1.zero_stage_eq_self h_loc_4813]
  calc T.o = T.exists_uniform_valuation_bound_of_is_algebraic (-E) (T.exists_uniform_valuation_bound_of_is_algebraic E T.o) := e.symm
    _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) Λ := (Ari_102.Closed_1.transform_le_transform_iff (-E) (T.iterate_mem_ratio_closure E _ h_loc_4813) h_loc_24903).mpr hb.1

end ExtendedRiemannHypothesis_1.Sub_100.FiniteIntegration_2

namespace ExtendedRiemannHypothesis_1.Sub_100.Closed_1

open Ari_102 ExtendedRiemannHypothesis_1.Sub_100.FiniteIntegration_2

variable {T : Closed_1} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

def norm_sq_mul_pow_le_sum_of_squares (h : TrivialPolynomialReduction T Λ) : ℝ := max 0 h.2.choose

theorem reduction_bound_nonneg (h : TrivialPolynomialReduction T Λ) : 0 ≤ norm_sq_mul_pow_le_sum_of_squares h := le_max_left _ _

theorem bounded_of_trivial_reduction (h : TrivialPolynomialReduction T Λ) : T.Bounded_1 Λ (norm_sq_mul_pow_le_sum_of_squares h) := by
  have h_loc_4813 : T.o ∈ T.C Unit := origin_mem_unit_cone_1
  obtain ⟨h1, h2⟩ := h.2.choose_spec
  exact And.intro ((Ari_102.Closed_1.span_power_bound_antitone_1 (le_max_right 0 _) h_loc_4813).trans h1)
    (h2.trans (Ari_102.Closed_1.span_power_bound_antitone_1 (neg_le_neg (le_max_right 0 _)) h_loc_4813))

theorem integrable_rel_of_change_point (h : TrivialPolynomialReduction T Λ) (x : (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.X) :
    IntegrableOn (fun r => Con_101.rel (⟨x.pt.1, x.pt.2⟩ : T.L Unit)
      (ShiftedValuedLattice.shift r (ShiftedValuedLattice.base : T.L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => Con_101.rel (ShiftedValuedLattice.base : T.L Unit)
      (ShiftedValuedLattice.shift r (⟨x.pt.1, x.pt.2⟩ : T.L Unit))) (Set.Ioi 0) := by
  have hb := bounded_of_trivial_reduction h
  constructor
  · refine integrable_on_shift_distance (E := norm_sq_mul_pow_le_sum_of_squares h) (c := (ShiftedValuedLattice.base : (T.prime_condition_change_point Λ h).L Unit))
      (fun s hs => ShiftedValuedLattice.base_le_shift s hs) (pow_le_shift_origin h hb) ?_
    exact (ProjectiveKobayashiChain.shifted_lattice_relation (norm_sq_mul_pow_le_sum_of_squares h) x).1.congr_fun (by intro r _; exact valuation_relation_of_trivial_reduction h _ _) measurableSet_Ioi
  · refine integrable_on_iterated_shift (E := norm_sq_mul_pow_le_sum_of_squares h) (c := (ShiftedValuedLattice.base : (T.prime_condition_change_point Λ h).L Unit))
      (fun s hs => x.chain s hs) (origin_le_shift_pow h hb) ?_
    exact (ProjectiveKobayashiChain.shifted_lattice_relation (-norm_sq_mul_pow_le_sum_of_squares h) x).2.congr_fun (by intro r _; exact valuation_relation_of_trivial_reduction h _ _) measurableSet_Ioi

theorem projective_specialization_bound (h : TrivialPolynomialReduction T Λ) (x : T.toCommensurableSublatticeFamily.X) :
    IntegrableOn (fun r => Con_101.rel (⟨x.pt.1, x.pt.2⟩ : (T.prime_condition_change_point Λ h).L Unit)
      (ShiftedValuedLattice.shift r (ShiftedValuedLattice.base : (T.prime_condition_change_point Λ h).L Unit))) (Set.Ioi 0) ∧
    IntegrableOn (fun r => Con_101.rel (ShiftedValuedLattice.base : (T.prime_condition_change_point Λ h).L Unit)
      (ShiftedValuedLattice.shift r (⟨x.pt.1, x.pt.2⟩ : (T.prime_condition_change_point Λ h).L Unit))) (Set.Ioi 0) := by
  have hb := bounded_of_trivial_reduction h
  constructor
  · refine integrable_on_shift_distance (E := norm_sq_mul_pow_le_sum_of_squares h) (c := (ShiftedValuedLattice.base : T.L Unit))
      (fun s hs => ShiftedValuedLattice.base_le_shift s hs) (origin_le_shift_pow h hb) ?_
    exact (ProjectiveKobayashiChain.shifted_lattice_relation (norm_sq_mul_pow_le_sum_of_squares h) x).1.congr_fun (by intro r _; exact (valuation_relation_of_trivial_reduction h _ _).symm)
      measurableSet_Ioi
  · refine integrable_on_iterated_shift (E := norm_sq_mul_pow_le_sum_of_squares h) (c := (ShiftedValuedLattice.base : T.L Unit))
      (fun s hs => x.chain s hs) (pow_le_shift_origin h hb) ?_
    exact (ProjectiveKobayashiChain.shifted_lattice_relation (-norm_sq_mul_pow_le_sum_of_squares h) x).2.congr_fun (by intro r _; exact (valuation_relation_of_trivial_reduction h _ _).symm)
      measurableSet_Ioi

def lift_change_point (h : TrivialPolynomialReduction T Λ) (x : (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.X) : T.toCommensurableSublatticeFamily.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (integrable_rel_of_change_point h x).1, (integrable_rel_of_change_point h x).2⟩

def change_reduction_point (h : TrivialPolynomialReduction T Λ) (x : T.toCommensurableSublatticeFamily.X) : (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.X :=
  ⟨⟨x.pt.1, x.pt.2⟩, x.chain, (projective_specialization_bound h x).1, (projective_specialization_bound h x).2⟩

theorem lattice_transport_isometry (h : TrivialPolynomialReduction T Λ) : Isometry (lift_change_point h) := by
  refine Isometry.of_dist_eq fun x y => ?_
  have key : ∀ (u v : (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.X) (r : ℝ),
      ProjectiveKobayashiChain.exists_monic_annihilator_of_commute (lift_change_point h u) (lift_change_point h v) r = ProjectiveKobayashiChain.exists_monic_annihilator_of_commute u v r := fun u v r =>
    calc ProjectiveKobayashiChain.exists_monic_annihilator_of_commute (lift_change_point h u) (lift_change_point h v) r
        = Con_101.rel (L := ↥(T.L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (ShiftedValuedLattice.shift (L := ↥(T.L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) := rfl
      _ = Con_101.rel (L := ↥((T.prime_condition_change_point Λ h).L Unit)) (⟨u.pt.1, u.pt.2⟩ : T.L Unit)
            (ShiftedValuedLattice.shift (L := ↥((T.prime_condition_change_point Λ h).L Unit)) r (⟨v.pt.1, v.pt.2⟩ : T.L Unit)) :=
          lattice_relative_value h _ _ r
      _ = ProjectiveKobayashiChain.exists_monic_annihilator_of_commute u v r := rfl
  rw [ProjectiveKobayashiChain.dist_eq_sqrt_integral, ProjectiveKobayashiChain.dist_eq_sqrt_integral]
  simp only [key]

theorem change_point_forward_fst (h : TrivialPolynomialReduction T Λ) (x : (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.X) : (lift_change_point h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((lift_change_point h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

theorem change_point_inverse_fst (h : TrivialPolynomialReduction T Λ) (x : T.toCommensurableSublatticeFamily.X) : (change_reduction_point h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((change_reduction_point h x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.prime_condition_change_point Λ h).L Unit)) rfl)

theorem transport_inverse_left (h : TrivialPolynomialReduction T Λ) (x : (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.X) : change_reduction_point h (lift_change_point h x) = x :=
  ProjectiveKobayashiChain.ext (Subtype.ext ((change_point_inverse_fst h (lift_change_point h x)).trans (change_point_forward_fst h x)))

theorem transport_inverse_right (h : TrivialPolynomialReduction T Λ) (x : T.toCommensurableSublatticeFamily.X) : lift_change_point h (change_reduction_point h x) = x :=
  ProjectiveKobayashiChain.ext (Subtype.ext ((change_point_forward_fst h (change_reduction_point h x)).trans (change_point_inverse_fst h x)))

def trdeg_of_independent_coordinate_polynomials (h : TrivialPolynomialReduction T Λ) : (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.X ≃ᵢ T.toCommensurableSublatticeFamily.X where
  toFun := lift_change_point h
  invFun := change_reduction_point h
  left_inv := transport_inverse_left h
  right_inv := transport_inverse_right h
  isometry_toFun := lattice_transport_isometry h

@[simp] theorem change_point_fst (h : TrivialPolynomialReduction T Λ) (x : (T.prime_condition_change_point Λ h).toCommensurableSublatticeFamily.X) : (trdeg_of_independent_coordinate_polynomials h x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id ((trdeg_of_independent_coordinate_polynomials h x).pt = (⟨x.pt.1, x.pt.2⟩ : T.L Unit)) rfl)

@[simp] theorem comap_symm_point (h : TrivialPolynomialReduction T Λ) (x : T.toCommensurableSublatticeFamily.X) : ((trdeg_of_independent_coordinate_polynomials h).symm x).pt.1 = x.pt.1 :=
  congrArg Subtype.val (@id (((trdeg_of_independent_coordinate_polynomials h).symm x).pt = (⟨x.pt.1, x.pt.2⟩ : (T.prime_condition_change_point Λ h).L Unit)) rfl)

theorem reduction_origin_lattice (h : TrivialPolynomialReduction T Λ) : (trdeg_of_independent_coordinate_polynomials h ProjectiveKobayashiChain.o).pt.1 = Λ :=
  (change_point_fst h ProjectiveKobayashiChain.o).trans (Ari_102.Closed_1.pow_unit_1 Λ)

def reduce_submodule (h : TrivialPolynomialReduction T Λ) (S : T.Sub ι) : T.Sub ι := Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-norm_sq_mul_pow_le_sum_of_squares h) S

theorem pow_inf_eq_reduce (h : TrivialPolynomialReduction T Λ) {S : T.Sub ι} (hS : T.PrincipalPartBasis S) {E : ℝ} (hE : norm_sq_mul_pow_le_sum_of_squares h ≤ E) :
    Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S = reduce_submodule h S := by
  have hSC : S ∈ T.C ι := hS.1
  have h_loc_4813 : T.o.pow ι ∈ T.C ι := T.matrix_card_le ι (T.mem_valuation_subring_of_is_integral_2 ι)
  have hle : Λ.pow ι ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-norm_sq_mul_pow_le_sum_of_squares h) (T.o.pow ι) := by
    rw [Ari_102.Closed_1.transform_pow _ origin_mem_unit_cone_1]
    exact Ari_102.int_102.Sub.span_insert_one_pow_mono (bounded_of_trivial_reduction h).2
  have key : T.exists_uniform_valuation_bound_of_is_algebraic (-E) S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-norm_sq_mul_pow_le_sum_of_squares h) (T.o.pow ι) = T.exists_uniform_valuation_bound_of_is_algebraic (-norm_sq_mul_pow_le_sum_of_squares h) S := by
    have e := congrArg (T.exists_uniform_valuation_bound_of_is_algebraic (-E)) (hS.2.2 (E - norm_sq_mul_pow_le_sum_of_squares h) (sub_nonneg.2 hE))
    rw [Ari_102.Closed_1.shift_inf _ hSC (T.iterate_mem_ratio_closure _ _ h_loc_4813), ← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ h_loc_4813, ← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hSC,
      show -E + (E - norm_sq_mul_pow_le_sum_of_squares h) = -norm_sq_mul_pow_le_sum_of_squares h by ring] at e
    exact e
  unfold reduce_submodule
  calc Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S = (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-norm_sq_mul_pow_le_sum_of_squares h) (T.o.pow ι)) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S := by
        rw [inf_eq_left.2 hle]
    _ = Λ.pow ι ⊓ (T.exists_uniform_valuation_bound_of_is_algebraic (-E) S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-norm_sq_mul_pow_le_sum_of_squares h) (T.o.pow ι)) := by
        rw [inf_assoc, inf_comm (T.exists_uniform_valuation_bound_of_is_algebraic (-norm_sq_mul_pow_le_sum_of_squares h) (T.o.pow ι))]
    _ = Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-norm_sq_mul_pow_le_sum_of_squares h) S := by rw [key]

theorem reduce_submodule_mono (h : TrivialPolynomialReduction T Λ) {S S' : T.Sub ι} (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (hle : S ≤ S') :
    reduce_submodule h S ≤ reduce_submodule h S' := by
  exact inf_le_inf_left _ ((Ari_102.Closed_1.transform_le_transform_iff _ hS hS').mpr hle)

theorem reduced_principal_part_basis (h : TrivialPolynomialReduction T Λ) {S : T.Sub ι} (hS : T.PrincipalPartBasis S) :
    (T.prime_condition_change_point Λ h).PrincipalPartBasis (reduce_submodule (T := T) h S) ∧ (T.prime_condition_change_point Λ h).exi_111 (reduce_submodule (T := T) h S) = T.exi_111 S := by
  exact lattice_inf_negative_power_eq h (reduction_bound_nonneg h) (bounded_of_trivial_reduction h) hS

theorem relative_weight_reduction (h : TrivialPolynomialReduction T Λ) {S : T.Sub ι} (hS : T.PrincipalPartBasis S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.prime_condition_change_point Λ h).relative_subobject_weight (reduce_submodule (T := T) h S) n = T.relative_subobject_weight S n - T.relative_subobject_weight S Λ := by
  exact relative_weight_difference h (reduction_bound_nonneg h) (bounded_of_trivial_reduction h) hS hn

theorem reduced_submodule_sum (h : TrivialPolynomialReduction T Λ) {κ : Type} [Fintype κ] {S : T.Sub ι} {S' : T.Sub κ} (hS : T.PrincipalPartBasis S)
    (hS' : T.PrincipalPartBasis S') : reduce_submodule h (S.sum_index_submodule S') = (reduce_submodule h S).sum_index_submodule (reduce_submodule h S') := by
  unfold reduce_submodule
  rw [Ari_102.Closed_1.scale_sum_index _ hS.1 hS'.1, Ari_102.int_102.Sub.pow_sum_index, Ari_102.int_102.Sub.sum_index_submodule_inf]

end ExtendedRiemannHypothesis_1.Sub_100.Closed_1
