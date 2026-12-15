module

public import P.SubmoduleLimitModel_M33884
public import P.RelNeTopOfGenericFiberwise_M88228

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.weighted_tuple_condition
open int_102 int_102.Sub
universe u
variable {R : Type} [CommRing R] {N : CommensurableSublatticeFamily.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N) in
def exists_valuation_adapted_coordinates (q : ℕ) : N.toint_102.Sub Unit := N.sublattice_at_level q Unit

theorem valuation_coordinates_antitone : Antitone (exists_valuation_adapted_coordinates N) := fun _ _ h => sublattice_at_level_antitone (Nat.cast_le.2 h)

@[simp] theorem adapted_pow_eq_sublattice (q : ℕ) : (exists_valuation_adapted_coordinates N q).pow ι = N.sublattice_at_level q ι := sublattice_at_level_pow q

def frame_relation_condition (B : N.toint_102.Sub ι) : Prop := Tendsto (fun q : ℕ => N.rel (N.sublattice_at_level q ι) B) atTop (𝓝 0)

theorem measure_condition_of_bounded_sum (h : N.SublatticeShiftAndTailConditions) {B : N.toint_102.Sub ι} (hB : B ∈ N.L ι) : frame_relation_condition B :=
  RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_of_tendsto_zero ((h.tails B hB).comp tendsto_natCast_atTop_atTop) (.of_forall fun _ => le_add_self)

theorem frame_relation_condition.exi_108 {B : N.toint_102.Sub κ} (hB : frame_relation_condition B) (t : Matrix κ ι R) : frame_relation_condition (B.exi_108 t) :=
  RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_of_tendsto_zero hB (.of_forall fun q => by
    rw [← N.rel_map_eq_rel_preimage]
    exact N.rel_monotone_left (map_sublattice_le t q) B)

theorem frame_relation_condition.mab_100 {B : N.toint_102.Sub ι} (hB : frame_relation_condition B) : N.SquareCornerBounds atTop (fun q : ℕ => B ⊔ N.sublattice_at_level q ι) fun _ => B :=
  (RelativeSubmoduleMeasure.SquareCornerBounds.hei_100 (.of_forall fun _ => le_rfl)).generated_sup_and_bound hB

variable (r : SubmoduleLimitModel N.toRelativeSubmoduleMeasure (exists_valuation_adapted_coordinates N)) {A B : N.toint_102.Sub ι} {C : N.toint_102.Sub κ}

def exists_map_of_aeval_eq_zero_iff (A : N.toint_102.Sub ι) : r.N.toint_102.Sub ι := r.lim fun _ => A

theorem initial_term_bottom : exists_map_of_aeval_eq_zero_iff r (⊥ : N.toint_102.Sub ι) = ⊥ := r.bot ι

theorem initial_term_sup (A B : N.toint_102.Sub ι) : exists_map_of_aeval_eq_zero_iff r (A ⊔ B) = exists_map_of_aeval_eq_zero_iff r A ⊔ exists_map_of_aeval_eq_zero_iff r B := r.sup antitone_const antitone_const

theorem initial_term_map (t : Matrix κ ι R) (A : N.toint_102.Sub ι) : exists_map_of_aeval_eq_zero_iff r (A.map t) = (exists_map_of_aeval_eq_zero_iff r A).map t := r.map t antitone_const

theorem tagged_preservation_mono (h : A ≤ B) : exists_map_of_aeval_eq_zero_iff r A ≤ exists_map_of_aeval_eq_zero_iff r B := r.mono antitone_const antitone_const fun _ => h

theorem initial_term_pow (U : N.toint_102.Sub Unit) : exists_map_of_aeval_eq_zero_iff r (U.pow ι) = (exists_map_of_aeval_eq_zero_iff r U).pow ι := by
  rw [coordinate_sup_eq, coordinate_sup_eq, Finset.apply_sup_eq_sup_comp (exists_map_of_aeval_eq_zero_iff r) (initial_term_sup r) (initial_term_bottom r)]
  exact Finset.sup_congr rfl fun j _ => initial_term_map r _ U

theorem initial_term_commutes_with_submodule_sum (A : N.toint_102.Sub ι) (C : N.toint_102.Sub κ) : exists_map_of_aeval_eq_zero_iff r (A.sum_index_submodule C) = (exists_map_of_aeval_eq_zero_iff r A).sum_index_submodule (exists_map_of_aeval_eq_zero_iff r C) := by
  classical
  rw [sum_index_submodule_eq_sup, sum_index_submodule_eq_sup, initial_term_sup, initial_term_map, initial_term_map]

theorem sup_power_filtration (A : N.toint_102.Sub ι) : PowerDominatingFiltration (exists_valuation_adapted_coordinates N) fun q => A ⊔ (exists_valuation_adapted_coordinates N q).pow ι :=
  power_dominating_sup valuation_coordinates_antitone antitone_const

theorem initial_term_eq_limit (A : N.toint_102.Sub ι) : exists_map_of_aeval_eq_zero_iff r A = r.lim fun q => A ⊔ (exists_valuation_adapted_coordinates N q).pow ι :=
  (r.sup_pow_eq_pow_sup valuation_coordinates_antitone antitone_const).symm

theorem rel_initial_term_eq (A : N.toint_102.Sub ι) (hB : frame_relation_condition B) : r.N.rel (exists_map_of_aeval_eq_zero_iff r A) (exists_map_of_aeval_eq_zero_iff r B) = N.rel A B := by
  rw [exists_map_of_aeval_eq_zero_iff, exists_map_of_aeval_eq_zero_iff, r.rel antitone_const antitone_const, sum_nat_abs_coeff_le]
  simp only [iInf_const, adapted_pow_eq_sublattice]
  refine le_antisymm (iSup_le fun q => N.rel_antitone_right_1 A le_sup_left) ?_
  have lim := Tendsto.const_add (⨆ q : ℕ, N.rel A (B ⊔ N.sublattice_at_level q ι)) hB.mab_100
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun q => (N.rel_triangle_1 A (B ⊔ N.sublattice_at_level q ι) B).trans
    (add_le_add (le_iSup (fun q : ℕ => N.rel A (B ⊔ N.sublattice_at_level q ι)) q) le_rfl)

theorem initial_term_le_iff (hB : frame_relation_condition B) : exists_map_of_aeval_eq_zero_iff r A ≤ exists_map_of_aeval_eq_zero_iff r B ↔ A ≤ B :=
  ⟨fun h => N.strict ((rel_initial_term_eq r A hB).symm.trans (r.N.ree_100 h)), tagged_preservation_mono r⟩

theorem initial_term_inf (hA : frame_relation_condition A) (hB : frame_relation_condition B) : exists_map_of_aeval_eq_zero_iff r (A ⊓ B) = exists_map_of_aeval_eq_zero_iff r A ⊓ exists_map_of_aeval_eq_zero_iff r B := by
  refine le_antisymm (le_inf (tagged_preservation_mono r inf_le_left) (tagged_preservation_mono r inf_le_right)) ?_
  rw [initial_term_eq_limit r A, initial_term_eq_limit r B, ← r.inf (sup_power_filtration A) (sup_power_filtration B)]
  refine r.limit_le_add_card_mul ((sup_power_filtration A).log_quadratic_bound (sup_power_filtration B)).anti antitone_const fun q => ?_
  simp only [adapted_pow_eq_sublattice]
  exact (hA.mab_100.log_quadratic_bound hB.mab_100).mono (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_sup_left)

theorem initial_term_commutes_with_matrix_bound (t : Matrix κ ι R) (hC : frame_relation_condition C) : exists_map_of_aeval_eq_zero_iff r (C.exi_108 t) = (exists_map_of_aeval_eq_zero_iff r C).exi_108 t := by
  refine le_antisymm (map_le_iff_le_comap_2.1 ((initial_term_map r t _).ge.trans (tagged_preservation_mono r (map_comap_le_1 t C)))) ?_
  rw [initial_term_eq_limit r C, ← r.comap t (sup_power_filtration C)]
  refine r.limit_le_add_card_mul ((sup_power_filtration C).exi_108 t).anti antitone_const fun q => ?_
  simp only [adapted_pow_eq_sublattice]
  exact RelativeSubmoduleMeasure.SquareCornerBounds.square_corner_bounds_of_tendsto_zero hC.mab_100
    (.of_forall fun _ => (N.rel_antitone_right_1 _ le_sup_left).trans (N.rel_comap_le t _ _))

variable (h : N.SublatticeShiftAndTailConditions)
include h

theorem initial_term_intersection_formula (t : Matrix κ ι R) (hA : A ∈ N.L ι) (hC : C ∈ N.L κ) :
    exists_map_of_aeval_eq_zero_iff r (A ⊓ C.exi_108 t) = exists_map_of_aeval_eq_zero_iff r A ⊓ (exists_map_of_aeval_eq_zero_iff r C).exi_108 t := by
  rw [initial_term_inf r (measure_condition_of_bounded_sum h hA) ((measure_condition_of_bounded_sum h hC).exi_108 t), initial_term_commutes_with_matrix_bound r t (measure_condition_of_bounded_sum h hC)]

omit h in
theorem initial_term_image_sup_closed : SupClosed (exists_map_of_aeval_eq_zero_iff r '' (N.L ι : Set (N.toint_102.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).supClosed hA hB, initial_term_sup r A B⟩

theorem initial_term_image_inf_closed : InfClosed (exists_map_of_aeval_eq_zero_iff r '' (N.L ι : Set (N.toint_102.Sub ι))) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  exact ⟨_, (N.L ι).infClosed hA hB, initial_term_inf r (measure_condition_of_bounded_sum h hA) (measure_condition_of_bounded_sum h hB)⟩

def matrix_sublattice (ι : Type) [Fintype ι] : Sublattice (r.N.toint_102.Sub ι) :=
  ⟨exists_map_of_aeval_eq_zero_iff r '' (N.L ι : Set (N.toint_102.Sub ι)), initial_term_image_sup_closed r, initial_term_image_inf_closed r h⟩

theorem coordinate_block_mem (hA : A ∈ N.L ι) : exists_map_of_aeval_eq_zero_iff r A ∈ matrix_sublattice r h ι := ⟨A, hA, rfl⟩

theorem matrix_sublattice_map_surjective : Function.Surjective fun A : N.L ι => (⟨_, coordinate_block_mem r h A.2⟩ : matrix_sublattice r h ι) := by
  rintro ⟨_, A, hA, rfl⟩
  exact ⟨⟨A, hA⟩, rfl⟩

def finite_order_iso (ι : Type) [Fintype ι] : N.L ι ≃o matrix_sublattice r h ι :=
  RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun A : N.L ι => (⟨_, coordinate_block_mem r h A.2⟩ : matrix_sublattice r h ι))
    fun _ B => initial_term_le_iff r (measure_condition_of_bounded_sum h B.2)) (matrix_sublattice_map_surjective r h)

@[simp] theorem order_iso_underlying (A : N.L ι) : (finite_order_iso r h ι A).1 = exists_map_of_aeval_eq_zero_iff r A.1 := rfl

def coordinate_sublattice_order_iso (s : ℝ) (ι : Type) [Fintype ι] : matrix_sublattice r h ι ≃o matrix_sublattice r h ι :=
  ((finite_order_iso r h ι).symm.trans (N.shift s ι)).trans (finite_order_iso r h ι)

theorem embedding_commutes_shift (s : ℝ) (A : N.L ι) : coordinate_sublattice_order_iso r h s ι (finite_order_iso r h ι A) = finite_order_iso r h ι (N.shift s ι A) := by
  simp only [coordinate_sublattice_order_iso, OrderIso.trans_apply, OrderIso.symm_apply_apply]

theorem initial_term_shift (s : ℝ) {S : matrix_sublattice r h ι} (A : N.L ι) (e : S.1 = exists_map_of_aeval_eq_zero_iff r A.1) :
    (coordinate_sublattice_order_iso r h s ι S).1 = exists_map_of_aeval_eq_zero_iff r (N.shift s ι A).1 := by
  rw [show S = finite_order_iso r h ι A from Subtype.ext e, embedding_commutes_shift, order_iso_underlying]

theorem matrix_sublattice_closed_under_limits (S : ℕ → r.N.toint_102.Sub ι) (T : r.N.toint_102.Sub ι) (hS : ∀ n, S n ∈ matrix_sublattice r h ι)
    (lim : Tendsto (fun n => r.N.rel (S n) T + r.N.rel T (S n)) atTop (𝓝 0)) : T ∈ matrix_sublattice r h ι := by
  choose a ha e using hS
  have fwd : r.N.SquareCornerBounds atTop S fun _ => T := .square_corner_bounds_of_tendsto_zero lim (.of_forall fun _ => le_self_add)
  have ranked_height_criterion : r.N.SquareCornerBounds atTop (fun _ => T) S := .square_corner_bounds_of_tendsto_zero lim (.of_forall fun _ => le_add_self)
  obtain ⟨b, hb⟩ := exists_ultralimit_functional (fun n => (⟨a n, ha n⟩ : N.L ι)) fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [← rel_initial_term_eq r _ (measure_condition_of_bounded_sum h (ha n)), ← rel_initial_term_eq r _ (measure_condition_of_bounded_sum h (ha m)), e, e, ← ENNReal.add_halves ε]
    refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add (hk m hm) (hk n hn))
    refine (add_le_add (r.N.rel_triangle_1 _ T _) (r.N.rel_triangle_1 _ T _)).trans_eq ?_
    ac_rfl
  have pow_deriv_comparison : r.N.SquareCornerBounds atTop S fun _ => exists_map_of_aeval_eq_zero_iff r b.1 := .square_corner_bounds_of_tendsto_zero hb (.of_forall fun n => by
    rw [← e, rel_initial_term_eq r _ (measure_condition_of_bounded_sum h b.2)]
    exact le_self_add)
  have h_loc_23524 : r.N.SquareCornerBounds atTop (fun _ => exists_map_of_aeval_eq_zero_iff r b.1) S := .square_corner_bounds_of_tendsto_zero hb (.of_forall fun n => by
    rw [← e, rel_initial_term_eq r _ (measure_condition_of_bounded_sum h (ha n))]
    exact le_add_self)
  exact ⟨b.1, b.2, le_antisymm (r.N.dir_103 (h_loc_23524.trans fwd)) (r.N.dir_103 (ranked_height_criterion.trans pow_deriv_comparison))⟩

def norm : CommensurableSublatticeFamily.{u} R where
  toCompleteStrictRank := r.N
  o := exists_map_of_aeval_eq_zero_iff r N.o
  L ι _ := matrix_sublattice r h ι
  mem_valuation_subring_of_is_integral_2 ι _ := ⟨_, N.mem_valuation_subring_of_is_integral_2 ι, initial_term_pow r N.o⟩
  fin := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    rw [← initial_term_pow, rel_initial_term_eq r _ (measure_condition_of_bounded_sum h hA), rel_initial_term_eq r _ (measure_condition_of_bounded_sum h (N.mem_valuation_subring_of_is_integral_2 ι))]
    exact N.fin A hA
  inf_matrix_preimage t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.inf_matrix_preimage t A hA B hB, initial_term_intersection_formula r h t hA hB⟩
  map_sup_mem t := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.map_sup_mem t A hA B hB, by rw [initial_term_sup, initial_term_map]⟩
  map_mem' t s polynomial_criterion_of_level_bounds := by
    constructor <;> rintro _ ⟨A, hA, rfl⟩
    exacts [⟨_, (N.map_mem' t s polynomial_criterion_of_level_bounds).1 A hA, initial_term_map r t A⟩,
      ⟨_, (N.map_mem' t s polynomial_criterion_of_level_bounds).2 A hA, initial_term_commutes_with_matrix_bound r s (measure_condition_of_bounded_sum h hA)⟩]
  sum_index_mem := by
    rintro ι κ _ _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨_, N.sum_index_mem A hA B hB, initial_term_commutes_with_submodule_sum r A B⟩
  closed := matrix_sublattice_closed_under_limits r h
  shift s ι _ := coordinate_sublattice_order_iso r h s ι
  shift_add s t ι _ S := by
    obtain ⟨A, rfl⟩ := (finite_order_iso r h ι).surjective S
    rw [embedding_commutes_shift, embedding_commutes_shift, embedding_commutes_shift, N.shift_add]
  rel_shift_shift s ι _ S T := by
    obtain ⟨A, rfl⟩ := (finite_order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (finite_order_iso r h ι).surjective T
    simp only [embedding_commutes_shift, order_iso_underlying]
    rw [rel_initial_term_eq r _ (measure_condition_of_bounded_sum h B.2), rel_initial_term_eq r _ (measure_condition_of_bounded_sum h (N.shift s ι B).2), N.rel_shift_shift]
  shift_bounds s ι _ hs := by
    rw [initial_term_shift r h s ⟨_, N.mem_valuation_subring_of_is_integral_2 ι⟩ (initial_term_pow r N.o).symm, ← initial_term_pow, rel_initial_term_eq r _ (measure_condition_of_bounded_sum h (N.mem_valuation_subring_of_is_integral_2 ι))]
    exact ⟨tagged_preservation_mono r (N.shift_bounds s ι hs).1, (N.shift_bounds s ι hs).2⟩
  shift_map s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (finite_order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (finite_order_iso r h κ).surjective T
    rw [initial_term_shift r h s ⟨_, N.map_sup_mem t A.1 A.2 B.1 B.2⟩ (by rw [initial_term_sup, initial_term_map]; rfl), N.shift_map,
      initial_term_sup, initial_term_map, embedding_commutes_shift, embedding_commutes_shift, order_iso_underlying, order_iso_underlying]
  matrix_family_compatibility s ι κ _ _ t S T := by
    obtain ⟨A, rfl⟩ := (finite_order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (finite_order_iso r h κ).surjective T
    rw [initial_term_shift r h s ⟨_, N.inf_matrix_preimage t A.1 A.2 B.1 B.2⟩ (initial_term_intersection_formula r h t A.2 B.2).symm, N.matrix_family_compatibility,
      initial_term_intersection_formula r h t (N.shift s ι A).2 (N.shift s κ B).2, embedding_commutes_shift, embedding_commutes_shift, order_iso_underlying, order_iso_underlying]
  rectangular_matrix_relation s ι κ _ _ _ t t' h_loc_16547 S := by
    obtain ⟨A, rfl⟩ := (finite_order_iso r h ι).surjective S
    rw [initial_term_shift r h s ⟨_, (N.map_mem' t t' h_loc_16547).1 A.1 A.2⟩ (initial_term_map r t A.1).symm,
      initial_term_shift r h s ⟨_, (N.map_mem' t t' h_loc_16547).2 A.1 A.2⟩ (initial_term_commutes_with_matrix_bound r t' (measure_condition_of_bounded_sum h A.2)).symm,
      (N.rectangular_matrix_relation s t t' h_loc_16547 A).1, (N.rectangular_matrix_relation s t t' h_loc_16547 A).2, initial_term_map,
      initial_term_commutes_with_matrix_bound r t' (measure_condition_of_bounded_sum h (N.shift s ι A).2), embedding_commutes_shift, order_iso_underlying]
    exact ⟨rfl, rfl⟩
  scalar_family_compatibility s ι κ _ _ S T := by
    obtain ⟨A, rfl⟩ := (finite_order_iso r h ι).surjective S
    obtain ⟨B, rfl⟩ := (finite_order_iso r h κ).surjective T
    rw [initial_term_shift r h s ⟨_, N.sum_index_mem A.1 A.2 B.1 B.2⟩ (initial_term_commutes_with_submodule_sum r A.1 B.1).symm, N.scalar_family_compatibility, initial_term_commutes_with_submodule_sum,
      embedding_commutes_shift, embedding_commutes_shift, order_iso_underlying, order_iso_underlying]

def symplectic_similitude_product_transport : N.OrderedFamilyIso (norm r h) where
  e ι _ := finite_order_iso r h ι
  rel _ _ A B := rel_initial_term_eq r A.1 (measure_condition_of_bounded_sum h B.2)
  o _ _ := Subtype.ext (initial_term_pow r N.o)
  shift s _ _ A := (embedding_commutes_shift r h s A).symm
  map t A _ _ := initial_term_map r t A.1
  subspace_correspondence_inf_matrix t A B := initial_term_intersection_formula r h t A.2 B.2
  sum_index_submodule A B := initial_term_commutes_with_submodule_sum r A.1 B.1

end Ari_102.weighted_tuple_condition
