import P.MatrixBoundsOfEntrywiseApprox_M77038

noncomputable section
namespace w_arith.BaseValGeom
open w_arith.PolyValuations Classical
namespace prime_valuation_condition_holds_2

section valuation_subrings_as_unit_balls
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

theorem exi_200 (x y z : K) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem exists_preimage_of_decomposition (x y : K) : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using exi_200 x y 0

def complexity_select_option (S : Set K) : K := if 0 ∈ S then 0 else Classical.epsilon (· ∈ S)
def permuted_coordinate_valuation_gap (b r : K) : Set K := {x | ‖x - b‖ < ‖r‖}
def valuation_det_le_of_span (b r : K) : Set K := {x | ‖x - b‖ ≤ ‖r‖}
def exists_independent_subfamily_span_eq (Z : Set K) (r b : K) : K := if (Z ∩ permuted_coordinate_valuation_gap b r).Nonempty then complexity_select_option (Z ∩ permuted_coordinate_valuation_gap b r) else complexity_select_option (permuted_coordinate_valuation_gap b r)

theorem select_mem {S : Set K} (h : S.Nonempty) : complexity_select_option S ∈ S := by
  unfold complexity_select_option
  split_ifs with h0
  · exact h0
  · exact Classical.epsilon_spec h

theorem select_eq_zero_of_mem {S : Set K} (h : 0 ∈ S) : complexity_select_option S = 0 := if_pos h

theorem local_subgroup_action_eq {b b' r : K} (h : ‖b - b'‖ < ‖r‖) : permuted_coordinate_valuation_gap b r = permuted_coordinate_valuation_gap b' r := by
  ext x
  exact ⟨fun hx => (exi_200 x b b').trans_lt (max_lt hx h),
    fun hx => (exi_200 x b' b).trans_lt (max_lt hx (by rwa [norm_sub_rev]))⟩

theorem valuation_ball_congr {b b' r : K} (h : ‖b - b'‖ ≤ ‖r‖) : valuation_det_le_of_span b r = valuation_det_le_of_span b' r := by
  ext x
  exact ⟨fun hx => (exi_200 x b b').trans (max_le hx h),
    fun hx => (exi_200 x b' b).trans (max_le hx (by rwa [norm_sub_rev]))⟩

theorem center_mem_ball {b r : K} (h : r ≠ 0) : b ∈ permuted_coordinate_valuation_gap b r := by simp [permuted_coordinate_valuation_gap, h]

theorem center_mem_valuation_set (b r : K) : b ∈ valuation_det_le_of_span b r := by simp [valuation_det_le_of_span]

theorem span_witness_mem_valuation_gap (Z : Set K) {r : K} (h : r ≠ 0) (b : K) : exists_independent_subfamily_span_eq Z r b ∈ permuted_coordinate_valuation_gap b r := by
  unfold exists_independent_subfamily_span_eq
  split_ifs with h0
  · exact (select_mem h0).2
  · exact select_mem ⟨b, center_mem_ball h⟩

theorem valuation_comparison_of_uniformizer {c a : K} (h : GeneratedFunctionAlgebra c a ∨ a = 0) : ‖a‖ < 1 := h.elim (·.1) fun h => by simp [h]

theorem move {c a b r : K} (h : ‖c‖ < max ‖a‖ ‖r‖) (hb : ‖a - b‖ ≤ ‖r‖) : ‖c‖ < max ‖b‖ ‖r‖ :=
  h.trans_le (max_le ((exists_preimage_of_decomposition a b).trans (max_le (hb.trans (le_max_right _ _)) (le_max_left _ _))) (le_max_right _ _))

theorem generated_algebra_of_mem_ball {c a r b x : K} (h : SmallRangeSequence c a r) (hb : ‖b - a‖ ≤ ‖r‖) (h0 : 0 ∉ permuted_coordinate_valuation_gap b r) (hx : x ∈ permuted_coordinate_valuation_gap b r) :
    GeneratedFunctionAlgebra c x := by
  have hxa : ‖x - a‖ ≤ ‖r‖ := (exi_200 x b a).trans (max_le (le_of_lt hx) hb)
  have hr : ‖r‖ ≤ ‖x‖ := by
    by_contra hlt
    apply h0
    rw [← local_subgroup_action_eq hx]
    simpa [permuted_coordinate_valuation_gap] using hlt
  refine ⟨(exists_preimage_of_decomposition x a).trans_lt (max_lt (hxa.trans_lt h.2.2.1) (valuation_comparison_of_uniformizer h.1)), Or.inr ?_⟩
  have := move h.2.2.2 (b := x) (by rwa [norm_sub_rev])
  rwa [max_eq_left hr] at this

structure FiniteSetWithZeroAndFinset (c : K) where
  Z : Set K
  G : Finset K
  fin : Z.Finite
  zero : 0 ∈ Z
  ok : ∀ z ∈ Z, GeneratedFunctionAlgebra c z ∨ z = 0
  inv_product_pos_and_le_inv_mul_pow : ∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1
  inj : ∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g'
  exi_138 : ∃ g ∈ G, ‖c‖ < ‖g‖
  dist : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ g ∈ G, ‖g‖ = ‖z - z'‖

variable {c : PadicAlgCl p} (Q : FiniteSetWithZeroAndFinset c)
def FiniteSetWithZeroAndFinset.V : Type := {q : K × K // q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ SmallRangeSequence c q.1 q.2 ∧ complexity_select_option (Q.Z ∩ valuation_det_le_of_span q.1 q.2) = q.1}
def FiniteSetWithZeroAndFinset.permutation_coefficient_relation (r r' : K) : Prop := ‖r‖ < ‖r'‖ ∧ ∀ g ∈ Q.G, ¬ (‖r‖ < ‖g‖ ∧ ‖g‖ < ‖r'‖)

theorem FiniteSetWithZeroAndFinset.exists_finite_generators_affine_image : Finite Q.V :=
  ((Q.fin.prod Q.G.finite_toSet).subset fun _ h => ⟨h.1, h.2.1⟩ :
    {q : K × K | q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ SmallRangeSequence c q.1 q.2 ∧ complexity_select_option (Q.Z ∩ valuation_det_le_of_span q.1 q.2) = q.1}.Finite).to_subtype

theorem FiniteSetWithZeroAndFinset.exists_vertex_near_center {z r : K} (hz : z ∈ Q.Z) (hr : r ∈ Q.G) (h : ‖c‖ < max ‖z‖ ‖r‖) :
    ∃ x : Q.V, x.1.2 = r ∧ ‖z - x.1.1‖ ≤ ‖r‖ := by
  have hm := select_mem (S := Q.Z ∩ valuation_det_le_of_span z r) ⟨z, hz, center_mem_valuation_set z r⟩
  have hn : ‖z - complexity_select_option (Q.Z ∩ valuation_det_le_of_span z r)‖ ≤ ‖r‖ := by rw [norm_sub_rev]; exact hm.2
  exact ⟨⟨(complexity_select_option (Q.Z ∩ valuation_det_le_of_span z r), r), hm.1, hr, ⟨Q.ok _ hm.1, (Q.inv_product_pos_and_le_inv_mul_pow r hr).1, (Q.inv_product_pos_and_le_inv_mul_pow r hr).2, move h hn⟩,
    by rw [← valuation_ball_congr hn]⟩, rfl, hn⟩

theorem FiniteSetWithZeroAndFinset.jacobian_power_relation_specialization (x : Q.V) (h : ‖x.1.1‖ ≤ ‖x.1.2‖) : x.1.1 = 0 :=
  x.2.2.2.2.symm.trans (select_eq_zero_of_mem ⟨Q.zero, by simpa [valuation_det_le_of_span] using h⟩)

theorem FiniteSetWithZeroAndFinset.exists_multiple_of_eigenvalue_mem {a r r' : K} (ha : a ∈ Q.Z) (h : Q.permutation_coefficient_relation r r') : Q.Z ∩ permuted_coordinate_valuation_gap a r' = Q.Z ∩ valuation_det_le_of_span a r := by
  ext z
  refine and_congr_right fun hz => ⟨fun h1 => ?_, fun h1 => lt_of_le_of_lt h1 h.1⟩
  by_contra h2
  have h3 : ‖r‖ < ‖z - a‖ := not_le.1 h2
  obtain ⟨g, hg, e⟩ := Q.dist z hz a ha (by rintro rfl; simp at h3; exact absurd h3 (not_lt.2 (norm_nonneg _)))
  exact h.2 g hg ⟨e ▸ h3, e ▸ h1⟩

theorem FiniteSetWithZeroAndFinset.independent_projection_fixed (x : Q.V) {r' : K} (h : Q.permutation_coefficient_relation x.1.2 r') : exists_independent_subfamily_span_eq Q.Z r' x.1.1 = x.1.1 := by
  unfold exists_independent_subfamily_span_eq
  rw [Q.exists_multiple_of_eigenvalue_mem x.2.1 h, if_pos ⟨_, x.2.1, center_mem_valuation_set _ _⟩, x.2.2.2.2]

theorem FiniteSetWithZeroAndFinset.exists_nearby_representative (x : Q.V) (b : K) (hb : ‖b - x.1.1‖ ≤ ‖x.1.2‖) :
    ‖exists_independent_subfamily_span_eq Q.Z x.1.2 b - b‖ < ‖x.1.2‖ ∧ (GeneratedFunctionAlgebra c (exists_independent_subfamily_span_eq Q.Z x.1.2 b) ∨ exists_independent_subfamily_span_eq Q.Z x.1.2 b = 0) := by
  have hm := span_witness_mem_valuation_gap Q.Z x.2.2.2.1.2.1 b
  refine ⟨hm, ?_⟩
  by_cases h0 : (Q.Z ∩ permuted_coordinate_valuation_gap b x.1.2).Nonempty
  · rw [exists_independent_subfamily_span_eq, if_pos h0]; exact Q.ok _ (select_mem h0).1
  · exact Or.inl (generated_algebra_of_mem_ball x.2.2.2.1 hb (fun h => h0 ⟨0, Q.zero, h⟩) hm)

theorem FiniteSetWithZeroAndFinset.exists_field_extension_of_integral (t : K) (h : ∃ g ∈ Q.G, ‖t‖ < ‖g‖) : ∃ g ∈ Q.G, Q.permutation_coefficient_relation t g := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖t‖ < ‖g‖).exists_min_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.2 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.1⟩)))⟩

theorem FiniteSetWithZeroAndFinset.rank_preserving_evaluation_bound (t : K) (h : ∃ g ∈ Q.G, ‖g‖ < ‖t‖) : ∃ g ∈ Q.G, Q.permutation_coefficient_relation g t := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖g‖ < ‖t‖).exists_max_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.1 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.2⟩)))⟩

theorem FiniteSetWithZeroAndFinset.top : ∃ x : Q.V, x.1.1 = 0 ∧ Q.permutation_coefficient_relation x.1.2 1 ∧ ∀ y : Q.V, (¬ ∃ g ∈ Q.G, ‖y.1.2‖ < ‖g‖) → y = x := by
  obtain ⟨symmetric_shear_conjugation, h0, hc⟩ := Q.exi_138
  obtain ⟨g, hg, hn⟩ := Q.rank_preserving_evaluation_bound 1 ⟨symmetric_shear_conjugation, h0, by simpa using (Q.inv_product_pos_and_le_inv_mul_pow symmetric_shear_conjugation h0).2⟩
  have hle : ∀ g' ∈ Q.G, ‖g'‖ ≤ ‖g‖ := fun g' h' =>
    not_lt.1 fun h => hn.2 g' h' ⟨h, by simpa using (Q.inv_product_pos_and_le_inv_mul_pow g' h').2⟩
  have key : ∀ y : Q.V, y.1.2 = g → y.1.1 = 0 := fun y e => by
    by_contra eva_108
    obtain ⟨g', h', e'⟩ := Q.dist _ y.2.1 0 Q.zero eva_108
    exact eva_108 (Q.jacobian_power_relation_specialization y (by rw [e]; simpa [e'] using hle g' h'))
  obtain ⟨x, e, -⟩ := Q.exists_vertex_near_center Q.zero hg (lt_max_of_lt_right (hc.trans_le (hle symmetric_shear_conjugation h0)))
  refine ⟨x, key x e, e ▸ hn, fun y hy => ?_⟩
  have e' : y.1.2 = g := Q.inj _ y.2.2.1 _ hg (le_antisymm (hle _ y.2.2.1) (not_lt.1 fun h => hy ⟨g, hg, h⟩))
  exact Subtype.ext (Prod.ext ((key y e').trans (key x e).symm) (e'.trans e.symm))

theorem FiniteSetWithZeroAndFinset.low : ∃ x : Q.V, x.1.1 = 0 ∧ Q.permutation_coefficient_relation c x.1.2 ∧ ∀ y : Q.V, y.1.1 = 0 → Q.permutation_coefficient_relation c y.1.2 → y = x := by
  obtain ⟨g, hg, hn⟩ := Q.exists_field_extension_of_integral c Q.exi_138
  obtain ⟨x, e, hx⟩ := Q.exists_vertex_near_center Q.zero hg (lt_max_of_lt_right hn.1)
  have x0 : x.1.1 = 0 := Q.jacobian_power_relation_specialization x (by rw [e]; simpa using hx)
  refine ⟨x, x0, e ▸ hn, fun y frame_residual hy => Subtype.ext (Prod.ext (frame_residual.trans x0.symm) ?_)⟩
  rw [e]
  exact Q.inj _ y.2.2.1 _ hg (le_antisymm (not_lt.1 fun h => hy.2 g hg ⟨hn.1, h⟩)
    (not_lt.1 fun h => hn.2 _ y.2.2.1 ⟨hy.1, h⟩))
end valuation_subrings_as_unit_balls

theorem ratio_gt_one_and_order_ne_zero {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, eta_100 (u g) = 0) (g h : F)
    (h0 : 0 < sum_109 (u (g / h))) : ¬ u (h / g) ≤ 1 ∧ (sum_109 (u g) ≠ 0 ∨ sum_109 (u h) ≠ 0) := by
  have eva_108 : u (g / h) ≠ 0 := fun e => by simp [e, sum_109] at h0
  have hg : u g ≠ 0 := fun e => eva_108 (by simp [e])
  have hh : u h ≠ 0 := fun e => eva_108 (by simp [e])
  have l1 := hu g
  have exists_square_decomposition_of_quartic := hu h
  rw [map_div₀] at h0 ⊢
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 hg
  obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.1 hh
  rw [← hx] at l1 h0 ⊢
  rw [← hy] at exists_square_decomposition_of_quartic h0 ⊢
  rw [← WithZero.coe_div] at h0 ⊢
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at l1 exists_square_decomposition_of_quartic h0 ⊢
  have e : (ofLex (Multiplicative.toAdd (x / y))).2 =
      (ofLex (Multiplicative.toAdd x)).2 - (ofLex (Multiplicative.toAdd y)).2 := rfl
  refine ⟨fun hle => ?_, by omega⟩
  rw [← WithZero.coe_one, WithZero.coe_le_coe, div_le_one'] at hle
  have := (Prod.Lex.le_iff (x := Multiplicative.toAdd y) (y := Multiplicative.toAdd x)).1 hle
  rw [l1, exists_square_decomposition_of_quartic] at this
  rcases this with h | h
  · exact lt_irrefl _ h
  · omega

end prime_valuation_condition_holds_2

end w_arith.BaseValGeom
