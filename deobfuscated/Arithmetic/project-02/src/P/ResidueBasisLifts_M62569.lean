import P.ResidueMemAdjoin_M78339

noncomputable section
namespace w_arith.UniformTestBounds.ValuedExtension_2
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

structure ResidueBasisLifts (W : ValuationSubring K) (f : L) where
  d : exists_bounded_irreducible_cover W f → ℕ
  rank : ∀ V, d V = finrank ((ResidueField W)⟮V.1.dist_le_of_rare_residue_error f⟯) V.1.extended_coordinate_values
  c : ∀ V : exists_bounded_irreducible_cover W f, Basis (Fin (d V)) ((ResidueField W)⟮V.1.dist_le_of_rare_residue_error f⟯) V.1.extended_coordinate_values
  b : (Σ V : exists_bounded_irreducible_cover W f, Fin (d V)) → L
  mem : ∀ i, b i ∈ preserves_product_and_polynomial_of_approx W.toSubring f
  self : ∀ i : (Σ V : exists_bounded_irreducible_cover W f, Fin (d V)), i.1.1.dist_le_of_rare_residue_error (b i) = c i.1 i.2
  other : ∀ (i : Σ V : exists_bounded_irreducible_cover W f, Fin (d V)) (V : exists_bounded_irreducible_cover W f), V ≠ i.1 → V.1.dist_le_of_rare_residue_error (b i) = 0

variable {W : ValuationSubring K} [IsAlgClosed K] [CharZero K] [Mie_100 K L] (h : UniformClosureHypotheses)
  (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem mem_cover_of_approximation (hf : Transcendental K f) {x : L} (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) : ∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V :=
  (((h.closure K L W hW f hf).2.2.2.2.1 x).1 hx).2

theorem exists_residue_basis_lifts_1 (hf : Transcendental K f) : Nonempty (ResidueBasisLifts W f) := by
  classical
  have hb := h.basic K L W hW
  have cl := h.closure K L W hW f hf
  haveI : IsAlgClosed (ResidueField W) := hb.1
  have fd : ∀ V : exists_bounded_irreducible_cover W f, FiniteDimensional ((ResidueField W)⟮V.1.dist_le_of_rare_residue_error f⟯) V.1.extended_coordinate_values := fun V => by
    haveI := (hb.2.2.1 V.1).1
    exact finite_dimensional_adjoin_transcendental (((hb.2.2.1 V.1).2.2.1 f).1 V.2)
  let d := fun V : exists_bounded_irreducible_cover W f => finrank ((ResidueField W)⟮V.1.dist_le_of_rare_residue_error f⟯) V.1.extended_coordinate_values
  let c := fun V : exists_bounded_irreducible_cover W f => Module.finBasis ((ResidueField W)⟮V.1.dist_le_of_rare_residue_error f⟯) V.1.extended_coordinate_values
  choose x hx using fun i : (Σ V : exists_bounded_irreducible_cover W f, Fin (d V)) =>
    cl.2.2.2.2.2.2.2.2 (Function.update (0 : ∀ V : ValuationExtensionWithFrame L W, V.extended_coordinate_values) i.1.1 (c i.1 i.2))
  choose p hp1 h_mem_2162 using fun i => cl.2.2.2.2.2.2.1 (x i) fun V hV => (hx i V hV).1
  have hw : ∀ i : (Σ V : exists_bounded_irreducible_cover W f, Fin (d V)), i.1.1.dist_le_of_rare_residue_error (aeval f (p i)) ≠ 0 := fun i =>
    ValuationExtensionWithFrame.residue_ne_zero_iff_valuation_eq_one _ |>.2 (hp1 i _ i.1.2)
  have h_lt_729 : ∀ i : (Σ V : exists_bounded_irreducible_cover W f, Fin (d V)), i.1.1.dist_le_of_rare_residue_error (aeval f (p i)) ∈ (ResidueField W)⟮i.1.1.dist_le_of_rare_residue_error f⟯ :=
    fun i => residue_aeval_mem_adjoin h hW i.1.2 ((pow_mul_aeval_mem_graded h hW i.1.2 _).1 ((i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le))
  let w : ∀ V : exists_bounded_irreducible_cover W f, Fin (d V) → ((ResidueField W)⟮V.1.dist_le_of_rare_residue_error f⟯)ˣ := fun V j =>
    Units.mk0 ⟨_, h_lt_729 ⟨V, j⟩⟩ fun e => hw ⟨V, j⟩ (congrArg Subtype.val e)
  refine ⟨⟨d, fun _ => rfl, fun V => (c V).unitsSMul (w V), fun i => aeval f (p i) * x i, h_mem_2162, fun i => ?_,
    fun i V hV => ?_⟩⟩
  · have hm := (i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le
    rw [i.1.1.reduce_prime_pow_mul hm (hx i _ i.1.2).1, (hx i _ i.1.2).2, Function.update_self, Basis.unitsSMul_apply,
      Units.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, Units.val_mk0]
  · have hm := (V.1.V.valuation_le_one_iff _).1 (hp1 i _ V.2).le
    rw [V.1.reduce_prime_pow_mul hm (hx i _ V.2).1, (hx i _ V.2).2, Function.update_of_ne (fun e => hV (Subtype.ext e)),
      Pi.zero_apply, mul_zero]

theorem addition_formula_derivatives (hf : Transcendental K f) (Λ : ResidueBasisLifts W f) [Fintype (exists_bounded_irreducible_cover W f)]
    {a : (Σ V : exists_bounded_irreducible_cover W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯) (eva_108 : ∃ i, a i ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ exists_bounded_irreducible_cover W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ exists_bounded_irreducible_cover W f, V.V.valuation (∑ i, a i / algebraMap K L t * Λ.b i) = 1 := by
  classical
  obtain ⟨t, t0, ht, ⟨⟨V, hV⟩, eventually_eq_of_equal_invariants⟩, _, h1⟩ := exists_common_valuation_scaling h hW hf ha eva_108
  refine ⟨t, t0, ht, V, hV, ?_⟩
  have bV : ∀ i, Λ.b i ∈ V.V := fun i => mem_cover_of_approximation h hW hf (Λ.mem i) V hV
  have sV : ∀ i, a i / algebraMap K L t ∈ V.V := fun i => ht i V hV
  let μ : Fin (Λ.d ⟨V, hV⟩) → (ResidueField W)⟮V.dist_le_of_rare_residue_error f⟯ := fun j =>
    ⟨V.dist_le_of_rare_residue_error (a ⟨⟨V, hV⟩, j⟩ / algebraMap K L t),
      residue_mem_adjoin h hW hf hV (div_mem (ha _) (IntermediateField.algebraMap_mem _ _)) (sV _)⟩
  have h_loc_10644 : V.dist_le_of_rare_residue_error (∑ i, a i / algebraMap K L t * Λ.b i) = ∑ j, μ j • Λ.c ⟨V, hV⟩ j := by
    rw [residue_sum_smul_2 _ _ _ fun i _ => V.V.mul_mem _ _ (sV i) (bV i), Fintype.sum_sigma,
      Finset.sum_eq_single (⟨V, hV⟩ : exists_bounded_irreducible_cover W f)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.reduce_prime_pow_mul (sV _) (bV _), Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩)
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.reduce_prime_pow_mul (sV _) (bV _), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  refine V.residue_ne_zero_iff_valuation_eq_one.1 fun e => ?_
  rw [h_loc_10644] at e
  have := Fintype.linearIndependent_iff.1 (Λ.c ⟨V, hV⟩).linearIndependent μ e eventually_eq_of_equal_invariants
  exact V.residue_ne_zero_iff_valuation_eq_one.2 (h1 V hV) (congrArg Subtype.val this)

theorem alg_100 (hf : Transcendental K f) (Λ : ResidueBasisLifts W f) [Fintype (exists_bounded_irreducible_cover W f)] :
    LinearIndependent K⟮f⟯ Λ.b := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => by_contra fun hi => ?_
  obtain ⟨t, t0, _, V, _, h1⟩ := addition_formula_derivatives h hW hf Λ (a := fun i => (g i : L)) (fun i => (g i).2)
    ⟨i, fun e => hi (Subtype.ext e)⟩
  have : ∑ i, (g i : L) / algebraMap K L t * Λ.b i = (algebraMap K L t)⁻¹ * ∑ i, g i • Λ.b i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
  rw [this, hg, mul_zero, map_zero] at h1
  exact zero_ne_one h1

theorem exists_embedding_tensor_retraction (hf : Transcendental K f) (Λ : ResidueBasisLifts W f) [Fintype (exists_bounded_irreducible_cover W f)]
    {a : (Σ V : exists_bounded_irreducible_cover W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (hx : ∀ V ∈ exists_bounded_irreducible_cover W f, ∑ i, a i * Λ.b i ∈ V.V) : ∀ i, ∀ V ∈ exists_bounded_irreducible_cover W f, a i ∈ V.V := by
  classical
  by_contra hc
  push_neg at hc
  obtain ⟨ist_101, half_support_integral, hV1, hi1⟩ := hc
  obtain ⟨t, t0, ht, V, hV, h1⟩ := addition_formula_derivatives h hW hf Λ ha ⟨ist_101, fun e => hi1 (e ▸ half_support_integral.V.zero_mem)⟩
  have mem_103 : t ∉ W := fun exists_ring_maps_with_nilpotent_images => hi1 (by
    have := half_support_integral.V.mul_mem _ _ (ht ist_101 half_support_integral hV1) ((algebra_map_mem_of_abs_le_one half_support_integral t).2 exists_ring_maps_with_nilpotent_images)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this)
  have tendsto_coeff_sum_smul : W.valuation t⁻¹ < 1 := (valuation_lt_one_iff_mem_1 W (inv_ne_zero t0)).2 (by rwa [inv_inv])
  have : ∑ i, a i / algebraMap K L t * Λ.b i = (∑ i, a i * Λ.b i) * algebraMap K L t⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_inv₀]; ring
  rw [this] at h1
  have := valuation_mul_lt_one_of_mem_left V.V (hx V hV) ((valuation_lt_one_transfer V _).2 tendsto_coeff_sum_smul)
  rw [h1] at this; exact lt_irrefl _ this

end w_arith.UniformTestBounds.ValuedExtension_2
