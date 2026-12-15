import P.AlgebraicIndependentOfAdjoinEqTop_M45373

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : coefficient_family_condition_1 r} {s : Finset (coefficient_family_condition_1 r)} {col I : Finset (Fin r)} {i : Fin r}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Submodule ℂ (InvolutionPreservingRepresentation ι)} {X Z : InvolutionPreservingRepresentation ι}
theorem comp {𝒟 : Set (ι → ℤ)} (h : ∀ d ∈ 𝒟, RationalBoxApproximation (coefficient_bound_of_algebraic_independence d) W) (m : Z ∈ W) (c : ι → ι → ℂ) (k : ∀ p q p' q', Z p q ≠ 0 → Z p' q' ≠ 0 →
    (∀ d ∈ 𝒟, d p - d q = d p' - d q') → c p q = c p' q') : (of fun p q => c p q * Z p q) ∈ W := by
  classical
  induction e : #{x : ι × ι | Z x.1 x.2 ≠ 0} using Nat.strong_induction_on generalizing Z with | _ n ih => ?_
  by_cases a : ∃ p q p' q', Z p q ≠ 0 ∧ Z p' q' ≠ 0 ∧ c p q ≠ c p' q'
  · obtain ⟨p, q, p', q', a, a', b⟩ := a
    obtain ⟨d, d1, d2⟩ : ∃ d ∈ 𝒟, d p - d q ≠ d p' - d q' := by simpa using mt (k p q p' q' a a') b
    have t : ∀ p q, Z p q ≠ 0 → (of fun x y => c x y * ((((d x - d y - (d p - d q) : ℤ) : ℂ)) * Z x y)) ∈ W := fun p q a =>
      ih _ (e ▸ card_lt_card ⟨fun x => by simp, fun l => by simpa [a] using @l (p, q)⟩)
        (Z := of fun x y => ((d x - d y - (d p - d q) : ℤ) : ℂ) * Z x y) (by
          convert sub_mem (h d d1 Z m) (W.smul_mem ((d p - d q : ℤ) : ℂ) m) using 1
          ext x y
          simp [coefficient_bound_of_algebraic_independence]; ring) (fun _ _ _ _ u v => k _ _ _ _ (right_ne_zero_of_mul u) (right_ne_zero_of_mul v)) rfl
    refine (W.smul_mem_iff (Int.cast_ne_zero.2 (sub_ne_zero.2 d2) : ((_ : ℤ) : ℂ) ≠ 0)).1 ?_
    convert sub_mem (t p' q' a') (t p q a) using 1
    ext x y
    simp; ring
  push Not at a
  by_cases z : ∃ p q, Z p q ≠ 0
  · obtain ⟨p, q, z⟩ := z
    convert W.smul_mem (c p q) m using 1
    ext x y
    by_cases u : Z x y = 0
    exacts [by simp [u], congrArg (· * Z x y) (a x y p q u z)]
  · push Not at z
    convert W.zero_mem using 1
    ext x y
    simp [z]
def sum_vanishes_iff_on_uniqueness_sets (X : InvolutionPreservingRepresentation ι) (W : Submodule ℂ (InvolutionPreservingRepresentation ι)) : Submodule ℂ (InvolutionPreservingRepresentation ι) := W.comap (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X)
theorem mem_commutator_preimage_iff : Z ∈ sum_vanishes_iff_on_uniqueness_sets X W ↔ X * Z - Z * X ∈ W := Iff.rfl
omit [DecidableEq ι] in
theorem ope_100 (h : X * Z - Z * X ∈ W) : Z * X - X * Z ∈ W := neg_sub (X * Z) _ ▸ neg_mem h
theorem RationalBoxApproximation.exists_integral_commutator_expansion {Y : InvolutionPreservingRepresentation ι} (a : RationalBoxApproximation X W) (b : RationalBoxApproximation Y W) : RationalBoxApproximation (X * Y - Y * X) W := fun Z m => by
  convert sub_mem (a _ (b Z m)) (b _ (a Z m)) using 1
  noncomm_ring
theorem exists_continuous_polynomial_divided_difference (d d' : ι → ℂ) : diagonal d * diagonal d' = diagonal d' * diagonal d := by simp [mul_comm]
theorem diagonal_eq_of_commute {C : InvolutionPreservingRepresentation ι} {d : ι → ℤ} (h : C * coefficient_bound_of_algebraic_independence d = coefficient_bound_of_algebraic_independence d * C) {p q : ι} (n : C p q ≠ 0) : d p = d q := by
  have := congrFun₂ h p q
  simp only [coefficient_bound_of_algebraic_independence, mul_diagonal, diagonal_mul, mul_comm (C p q)] at this
  exact_mod_cast (mul_right_cancel₀ n this).symm
theorem exists_field_containing_roots {C : InvolutionPreservingRepresentation ι} {d d' : ι → ℂ} (h : ∀ p q, C p q ≠ 0 → d q = d' p) : C * diagonal d = diagonal d' * C :=
  Matrix.ext fun p q => by
    rw [mul_diagonal, diagonal_mul]
    by_cases z : C p q = 0
    exacts [by simp [z], h p q z ▸ mul_comm _ _]
end

theorem commutator_invariant_form_expansion {Y Z : InvolutionPreservingRepresentation s} {W : Submodule ℂ (InvolutionPreservingRepresentation s)} (m : Z ∈ local_number_field_estimate A ϖ s col I)
    (a : ∀ v, ArithmeticProjectorData A I v → Y * complex_vector_action A ϖ s col v - complex_vector_action A ϖ s col v * Y ∈ W)
    (b : ∀ i ∈ I, Y * invariant_form_coordinates A ϖ s (Pi.single i 1) - invariant_form_coordinates A ϖ s (Pi.single i 1) * Y ∈ W) : Y * Z - Z * Y ∈ W :=
  mem_commutator_preimage_iff.1 (coordinate_span_le (P := sum_vanishes_iff_on_uniqueness_sets Y W) a b m)
theorem rep {Z : InvolutionPreservingRepresentation s} (h : Z ∈ local_number_field_estimate A ϖ s col I) : (∀ p q, Z p q ≠ 0 → q.1 - p.1 = 0 ∨ ArithmeticProjectorData A I (q.1 - p.1)) ∧
    diagonal Z.diag ∈ Submodule.span ℂ ((fun i => invariant_form_coordinates A ϖ s (Pi.single i 1)) '' I) ∧
    ∀ v ≠ 0, ∃ c : ℂ, (of fun p q : s => (if q.1 - p.1 = v then 1 else 0) * Z p q) = c • complex_vector_action A ϖ s col v := by
  induction h using Submodule.span_induction with
  | mem Z h =>
    rcases h with ⟨u, h, rfl⟩ | ⟨i, h, rfl⟩
    · have n : u ≠ 0 := fun z => by simpa [z] using h.1
      refine ⟨fun p q a => .inr ?_, ?_, fun v _ => ⟨if u = v then 1 else 0, Matrix.ext fun p q => ?_⟩⟩
      · rwa [(ite_ne_right_iff.1 a).1, add_sub_cancel_left]
      · rw [show (complex_vector_action A ϖ s col u).diag = 0 from funext fun p => by simp [complex_vector_action, n], diagonal_zero']
        exact zero_mem _
      · simp only [complex_vector_action, of_apply, Matrix.smul_apply, ← sub_eq_iff_eq_add', smul_eq_mul]
        grind
    · refine ⟨fun p q a => .inl ?_, Submodule.subset_span ⟨i, h, by simp [basis_action_eq_diagonal]⟩, fun v n => ⟨0, Matrix.ext fun p q => ?_⟩⟩
      · rw [(ite_ne_right_iff.1 a).1, sub_self]
      · by_cases e : p = q <;> simp [e, n.symm]
  | zero => exact ⟨by simp, by simp, fun v _ => ⟨0, by ext; simp⟩⟩
  | add X Y _ _ a b =>
    refine ⟨fun p q n => (not_and_or.1 fun z => n (by simp [z])).elim (a.1 p q) (b.1 p q), ?_, fun v n => ?_⟩
    · exact Set.mem_of_eq_of_mem (diagonal_add _ _).symm (add_mem a.2.1 b.2.1)
    · obtain ⟨⟨c, e⟩, d, f⟩ := And.intro (a.2.2 v n) (b.2.2 v n)
      exact ⟨c + d, by rw [add_smul, ← e, ← f]; ext; exact mul_add _ _ _⟩
  | smul t X _ a =>
    refine ⟨fun p q n => a.1 p q (right_ne_zero_of_mul n), ?_, fun v n => ?_⟩
    · simpa [diagonal_smul] using Submodule.smul_mem _ t a.2.1
    · obtain ⟨c, e⟩ := a.2.2 v n
      exact ⟨t * c, by rw [mul_smul, ← e]; ext; exact mul_left_comm _ _ _⟩
theorem eventually_det_norm_controls_sum {Z : InvolutionPreservingRepresentation s} {P : Submodule ℂ (InvolutionPreservingRepresentation s)} (h : Z ∈ local_number_field_estimate A ϖ s col I)
    (a : ∀ p q, Z p q ≠ 0 → q.1 - p.1 ≠ 0 ∧ complex_vector_action A ϖ s col (q.1 - p.1) ∈ P) : Z ∈ P := by
  classical
  rw [show Z = ∑ v ∈ image (fun x : s × s => x.2.1 - x.1.1) {x | Z x.1 x.2 ≠ 0}, of fun p q : s =>
    (if q.1 - p.1 = v then 1 else 0) * Z p q from Matrix.ext fun p q => by
      simp only [Matrix.sum_apply, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq]
      exact (ite_eq_left_iff.2 fun n => by_contra fun z => n (mem_image.2 ⟨(p, q), by simpa [eq_comm] using z, rfl⟩)).symm]
  refine sum_mem fun v m => ?_
  obtain ⟨x, b, rfl⟩ := mem_image.1 m
  obtain ⟨c, e⟩ := (rep h).2.2 _ (a _ _ (mem_filter.1 b).2).1
  exact e ▸ P.smul_mem c (a _ _ (mem_filter.1 b).2).2

namespace PositiveCartanMatrix
variable (w : PositiveCartanMatrix A ϖ s col)
include w
theorem eval_eq_zero_iff_of_equiv (a : ∀ i ∉ I, v i = 0) (b : ∀ i ∈ I, (A *ᵥ v) i = 0) : v = 0 := by_contra fun n => (w.pos v n).ne'
  (sum_eq_zero fun i _ => by by_cases e : i ∈ I <;> simp [a, b, e])
theorem det_scaled_evaluations_eq_smul (p q : s) : v ⬝ᵥ wt A ϖ p - v ⬝ᵥ wt A ϖ q = v ⬝ᵥ A *ᵥ (q.1 - p.1) := by
  rw [← add_sub_cancel p.1 q.1, w.weight_add, dotProduct_sub, sub_sub_cancel, add_sub_cancel_left]
theorem weight_submonoid (u : coefficient_family_condition_1 r) : RationalBoxApproximation (invariant_form_coordinates A ϖ s u) (local_number_field_estimate A ϖ s col I) := fun _ m => commutator_invariant_form_expansion m
  (fun _ a => w.commutator_eq_pairing_smul ▸ Submodule.smul_mem _ _ (variable_mem_neg_weight a)) fun _ _ => Set.mem_of_eq_of_mem (sub_eq_zero.2 (exists_continuous_polynomial_divided_difference _ _)) (zero_mem _)
theorem exists_simple_lie_retract : ∀ X ∈ local_number_field_estimate A ϖ s col I, RationalBoxApproximation X (local_number_field_estimate A ϖ s col I) := fun X a Z b => commutator_invariant_form_expansion b (fun v c => ope_100
  (commutator_invariant_form_expansion a (fun u d => (by
    by_cases e : -1 ≤ v ⬝ᵥ A *ᵥ u
    · rw [w.exists_integral_commutator_expansion c d e]
      split_ifs with k
      exacts [Submodule.smul_mem _ _ (variable_mem_neg_weight ⟨by rw [w.sq_le_sum_norm_pow_sq, c.1, d.1, k]; rfl, fun i n => by simp [c.2 i n, d.2 i n]⟩), by simp]
    obtain rfl : u = -v := eq_neg_of_add_eq_zero_right (by_contra fun n => by
      have := w.pos _ n
      rw [w.sq_le_sum_norm_pow_sq, c.1, d.1] at this
      omega)
    have := w.action_gram_eq_invariant c ▸ coordinates_mem_of_support (col := col) c.2
    rwa [w.IntegralMatrixLift, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Submodule.smul_mem_iff _ (left_ne_zero_of_mul_eq_one eighth_power_relation_estimate)] at this))
    fun _ _ => ope_100 (w.weight_submonoid _ _ (variable_mem_neg_weight c)))) fun _ _ => ope_100 (w.weight_submonoid _ _ a)
open scoped ComplexOrder in
theorem cont_diff_at_smul_fderiv_apply (c : weighted_complex_coordinate_condition A I) : WeightedIrreducibilityBounds (local_number_field_estimate A ϖ s col I) := by
  classical
  refine ⟨w.exists_simple_lie_retract, ?_, fun W le st => or_iff_not_imp_left.2 fun n => le_antisymm le ?_⟩
  · obtain ⟨i, a⟩ := card_pos.1 (two_pos.trans_le c.1)
    refine ⟨_, coordinates_mem_of_support (w.projector_single_of_mem a).2, fun k => smul_ne_zero ?_ (w.single_coordinate_action_ne_zero i) (w.commutator_eq_pairing_smul.symm.trans (sub_eq_zero.2 (k _ (variable_mem_neg_weight (w.projector_single_of_mem a)))))⟩
    simp [w.two]
  have shifted_commutator_sandwich_eq_zero : ∀ v, ArithmeticProjectorData A I v → complex_vector_action A ϖ s col v ∈ W → invariant_form_coordinates A ϖ s v ∈ W := fun v a b => w.action_gram_eq_invariant a ▸ ope_100 (st _ (w.transpose_action_mem_lattice a) _ b)
  have mul_106 : ∀ u v, ArithmeticProjectorData A I v → invariant_form_coordinates A ϖ s u ∈ W → u ⬝ᵥ A *ᵥ v ≠ 0 → complex_vector_action A ϖ s col v ∈ W := fun u v a b e =>
    (W.smul_mem_iff (Int.cast_ne_zero.2 e : ((_ : ℤ) : ℂ) ≠ 0)).1 (w.commutator_eq_pairing_smul ▸ ope_100 (st _ (variable_mem_neg_weight a) _ b))
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ Z ∈ W, ∀ p q, Z p q ≠ 0 → ArithmeticProjectorData A I (q.1 - p.1) → ∃ i ∈ I, complex_vector_action A ϖ s col (Pi.single i 1) ∈ W := fun Z m p q z a => by
    obtain ⟨evr_100, -, blm_100⟩ := rep (le m)
    obtain ⟨t, e⟩ := blm_100 (q.1 - p.1) fun z => by simpa [z] using a.1
    have sp : ∀ p q, Z p q ≠ 0 → ∀ i ∉ I, (q.1 - p.1) i = 0 := fun p q z i n => (evr_100 p q z).elim (congrFun · i) (·.2 i n)
    have := comp (𝒟 := (fun i (p : s) => Pi.single i 1 ⬝ᵥ wt A ϖ p.1) '' I) (Set.forall_mem_image.2 fun i b =>
      st _ (coordinates_mem_of_support (w.projector_single_of_mem b).2)) m (fun x y => if y.1 - x.1 = q.1 - p.1 then 1 else 0) fun x y x' y' u u' k => by
        rw [sub_eq_zero.1 (w.eval_eq_zero_iff_of_equiv (v := y.1 - x.1 - (y'.1 - x'.1)) (fun i n => by rw [Pi.sub_apply, sp _ _ u i n, sp _ _ u' i n]; rfl)
          fun i b => by
            have := k _ ⟨i, b, rfl⟩
            simp only [w.det_scaled_evaluations_eq_smul] at this
            simpa [mulVec_sub _ (y.1 - x.1), sub_eq_zero] using this)]
    rw [e] at this
    obtain ⟨i, b, d⟩ := a.ex
    exact ⟨i, b, mul_106 _ _ (w.projector_single_of_mem b) (shifted_commutator_sandwich_eq_zero _ a ((W.smul_mem_iff fun t0 => z (by simpa [t0] using congrFun₂ e p q)).1 this))
      (by rw [w.differential_anticommutes_with_action, one_mul]; exact right_ne_zero_of_mul d.ne')⟩
  have scaled_product_le_scaled_sq := (c.2 {i ∈ I | complex_vector_action A ϖ s col (Pi.single i 1) ∈ W} (filter_subset _ _) ?_ fun i a j b z => mem_filter.2
    ⟨b, mul_106 _ _ (w.projector_single_of_mem b) (shifted_commutator_sandwich_eq_zero _ (w.projector_single_of_mem (mem_filter.1 a).1) (mem_filter.1 a).2) (by simpa using z)⟩).ge
  · have connected_invariant_open_comparison := fun i a => shifted_commutator_sandwich_eq_zero _ (w.projector_single_of_mem a) (mem_filter.1 (@scaled_product_le_scaled_sq i a)).2
    exact coordinate_span_le (fun v a => let ⟨i, b, d⟩ := a.ex; mul_106 _ _ a (connected_invariant_open_comparison i b) (by simpa using right_ne_zero_of_mul d.ne')) connected_invariant_open_comparison
  obtain ⟨Z, m, z⟩ := (Submodule.ne_bot_iff _).1 n
  by_contra ne
  replace ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fun Z m p q a b => ne ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection Z m p q a b).imp fun _ => mem_filter.2)
  have derivation_eq_on_transcendence_basis : ∀ Z ∈ W, Z = diagonal Z.diag := fun Z m => Matrix.ext fun p q => by
    by_cases e : p = q
    · simp [e]
    · exact (by_contra fun a => ((rep (le m)).1 p q a).elim (fun b => e (Subtype.ext (sub_eq_zero.1 b).symm))
        (ad_mul_vec_eq_inclusion_mul_ad_mul_projection Z m p q a) : Z p q = 0).trans (diagonal_apply_ne _ e).symm
  refine z (trace_conjTranspose_mul_self_eq_zero_iff.1 (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ
    LinearMap.mulLeft ℂ Zᴴ)).2 (Set.forall_mem_image.2 fun i a => ?_) (Set.mem_of_eq_of_mem (derivation_eq_on_transcendence_basis Z m) (rep (le m)).2.1)))
  have e : complex_vector_action A ϖ s col (Pi.single i 1) * Z = Z * complex_vector_action A ϖ s col (Pi.single i 1) := sub_eq_zero.1 ((derivation_eq_on_transcendence_basis _ (st _ (variable_mem_neg_weight (w.projector_single_of_mem a)) Z m)).trans
    (by rw [derivation_eq_on_transcendence_basis Z m]; ext p q; simp [diagonal_apply, mul_comm]))
  have t : (invariant_form_coordinates A ϖ s (Pi.single i 1) * Z).trace = 0 := by
    rw [← w.action_gram_eq_invariant (w.projector_single_of_mem a), sub_mul, trace_sub, mul_assoc _ᵀ, e, mul_assoc, trace_mul_comm, mul_assoc, sub_self]
  simpa [← trace_conjTranspose, basis_action_eq_diagonal, Pi.star_def] using congrArg star t
theorem exists_local_analytic_factorization : IsLeast {W : Submodule ℂ (InvolutionPreservingRepresentation s) | (∀ X ∈ W, RationalBoxApproximation X W) ∧ ∀ i ∈ I, complex_vector_action A ϖ s col (Pi.single i 1) ∈ W ∧
    (complex_vector_action A ϖ s col (Pi.single i 1))ᵀ ∈ W} (local_number_field_estimate A ϖ s col I) := by
  refine ⟨⟨w.exists_simple_lie_retract, fun i a => ⟨variable_mem_neg_weight (w.projector_single_of_mem a), w.transpose_action_mem_lattice (w.projector_single_of_mem a)⟩⟩, fun W ⟨a, b⟩ => ?_⟩
  have n : ∀ u v, map_polynomial_family_comp A col u v ≠ 0 := fun _ _ => left_ne_zero_of_mul_eq_one eighth_power_relation_estimate
  have z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → complex_vector_action A ϖ s col (Pi.single i c) ∈ W ∧ ArithmeticProjectorData A I (Pi.single i c) := by
    rintro i m _ (rfl | rfl)
    · exact ⟨(b i m).1, w.projector_single_of_mem m⟩
    · rw [Pi.single_neg]
      exact ⟨(W.smul_mem_iff (n _ _)).1 (w.IntegralMatrixLift ▸ (b i m).2), (w.projector_single_of_mem m).exi_106⟩
  refine coordinate_span_le (fun v => w.arithmetic_projector_induction (P := fun v => complex_vector_action A ϖ s col v ∈ W) (fun i m c e => (z i m c e).1) fun i m c e v h k ih => ?_)
    fun i m => w.action_gram_eq_invariant (w.projector_single_of_mem m) ▸ a _ (b i m).1 _ (b i m).2
  have := a _ ih _ (z i m c e).1
  rwa [w.exists_integral_commutator_expansion h (z i m c e).2 (by rw [w.differential_anticommutes_with_action, k]), w.differential_anticommutes_with_action, if_pos k, W.smul_mem_iff (n _ _)] at this
end PositiveCartanMatrix

end finite_scale_index.bounded_affine_hypersurface_realization
