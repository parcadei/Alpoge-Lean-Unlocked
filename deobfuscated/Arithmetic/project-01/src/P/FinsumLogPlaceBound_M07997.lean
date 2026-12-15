module
public import P.FinsumPlacesEqInfiniteAddFinite_M70594

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.AbsoluteValueExtensionLaws
open NumberField Module w_arith.MonotoneChainCompleteness

variable {F : Type} [Field F] [NumberField F]

private lemma place_norm_pos_nat (w : Place_1 F) (N : ℕ+) : 0 < w.norm ((N : ℕ) : F) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  rcases w with v | v
  · exact pow_pos (v.pos_iff.2 hx) _
  · exact FinitePlace.pos_iff.2 hx

private lemma log_place_bound_eq_abs_log (w : Place_1 F) (N : ℕ+) :
    Real.log (w.bound N) = |Real.log (w.norm ((N : ℕ) : F))| := by
  have ha := place_norm_pos_nat w N
  rw [Place_1.bound, abs_eq_max_neg, ← Real.log_inv]
  rcases le_total (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹ with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ha h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (inv_pos.2 ha) h)]

private lemma log_norm_infinite_place_nat (v : InfinitePlace F) (N : ℕ+) :
    Real.log (Place_1.norm (Sum.inl v : Place_1 F) ((N : ℕ) : F)) = v.mult * Real.log (N : ℕ) := by
  simp only [Place_1.norm, InfinitePlace.map_natCast, Real.log_pow]

private lemma finite_place_norm_nat_le_one (v : FinitePlace F) (N : ℕ+) : Place_1.norm (Sum.inr v : Place_1 F) ((N : ℕ) : F) ≤ 1 := by
  simp only [Place_1.norm]
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  apply HeightOneSpectrum.adicAbv_natCast_le_one

private lemma sum_log_norm_infinite_places_nat (N : ℕ+) :
    ∑ v : InfinitePlace F, Real.log (Place_1.norm (Sum.inl v : Place_1 F) ((N : ℕ) : F)) =
      finrank ℚ F * Real.log (N : ℕ) := by
  simp only [log_norm_infinite_place_nat]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem finsum_log_place_bound (N : ℕ+) :
    ∑ᶠ w : Place_1 F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ) := by
  have hx : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 N.ne_zero
  have hfin : {v : FinitePlace F | Place_1.norm (Sum.inr v : Place_1 F) ((N : ℕ) : F) ≠ 1}.Finite :=
    (finite_place_norm_ne_one hx).preimage Sum.inr_injective.injOn
  have hsupp : (fun v : FinitePlace F => Real.log (Place_1.norm (Sum.inr v : Place_1 F) ((N : ℕ) : F))).support.Finite :=
    hfin.subset fun v wed_100 h => wed_100 (by beta_reduce; rw [h, Real.log_one])
  have h_loc_19203 : (fun v : FinitePlace F => Real.log (Place_1.bound (Sum.inr v : Place_1 F) N)).support.Finite :=
    hfin.subset fun v wed_100 h => wed_100 (by beta_reduce; rw [log_place_bound_eq_abs_log, h, Real.log_one, abs_zero])
  have height_bound_prod := sum_log_norm_eq_zero hx
  rw [finsum_places_eq_infinite_add_finite _ hsupp, sum_log_norm_infinite_places_nat] at height_bound_prod
  have hinl : ∀ v : InfinitePlace F, Real.log (Place_1.bound (Sum.inl v : Place_1 F) N) =
      Real.log (Place_1.norm (Sum.inl v : Place_1 F) ((N : ℕ) : F)) := fun v => by
    rw [log_place_bound_eq_abs_log, abs_of_nonneg]
    rw [log_norm_infinite_place_nat]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 N.pos))
  have hinr : ∀ v : FinitePlace F, Real.log (Place_1.bound (Sum.inr v : Place_1 F) N) =
      -Real.log (Place_1.norm (Sum.inr v : Place_1 F) ((N : ℕ) : F)) := fun v => by
    rw [log_place_bound_eq_abs_log, abs_of_nonpos (Real.log_nonpos (place_norm_pos_nat _ N).le (finite_place_norm_nat_le_one v N))]
  rw [finsum_places_eq_infinite_add_finite _ h_loc_19203]
  simp only [hinl, hinr, sum_log_norm_infinite_places_nat, finsum_neg_distrib]
  linarith
end w_arith.MonotoneChainCompleteness.AbsoluteValueExtensionLaws
