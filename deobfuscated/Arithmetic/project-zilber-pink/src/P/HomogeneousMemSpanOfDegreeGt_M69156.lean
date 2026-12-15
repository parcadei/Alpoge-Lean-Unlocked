import Mathlib

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_polynomial_data_condition_1
open Matrix Polynomial
variable {n : ℕ} {H B : Matrix (Fin n) (Fin n) ℂ} {V : Submodule ℂ (Fin n → ℂ)} {z : Fin n → ℂ} {a : ℂ}
def IntegralMatrixHypotheses (B : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) : Prop := ∃ z, z ≠ 0 ∧ B *ᵥ z = a • z
def eval_sum_smul_basis (B : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.eqLocus B.mulVecLin (a • LinearMap.id)
theorem commuting_preserves_eigenspace (c : H * B = B * H) (a : ℂ) : ∀ v ∈ eval_sum_smul_basis B a, H *ᵥ v ∈ eval_sum_smul_basis B a := fun v (e : B *ᵥ v = a • v) =>
  show B *ᵥ H *ᵥ v = a • H *ᵥ v by rw [mulVec_mulVec, ← c, ← mulVec_mulVec, e, mulVec_smul]
section
variable (h : H * H * H = H)
include h
theorem invariant_le_span_small_eigenvectors (i : ∀ v ∈ V, H *ᵥ v ∈ V) : V ≤ Submodule.span ℂ {u | u ∈ V ∧ ∃ k : ℤ, |k| ≤ 1 ∧ H *ᵥ u = (k : ℂ) • u} := fun z m => by
  have e : H *ᵥ H *ᵥ H *ᵥ z = H *ᵥ z := by rw [mulVec_mulVec, mulVec_mulVec, h]
  rw [show z = (z - H *ᵥ H *ᵥ z) + (2 : ℂ)⁻¹ • ((H *ᵥ H *ᵥ z + H *ᵥ z) + (H *ᵥ H *ᵥ z - H *ᵥ z)) by module]
  exact add_mem (Submodule.subset_span ⟨sub_mem m (i _ (i _ m)), 0, by simp, by rw [mulVec_sub, e]; simp⟩)
    (Submodule.smul_mem _ _ (add_mem
      (Submodule.subset_span ⟨add_mem (i _ (i _ m)) (i _ m), 1, by simp, by rw [mulVec_add, e, add_comm]; simp⟩)
      (Submodule.subset_span ⟨sub_mem (i _ (i _ m)) (i _ m), -1, by simp, by rw [mulVec_sub, e]; simp⟩)))
theorem exists_small_weight_eigenvector (i : ∀ v ∈ V, H *ᵥ v ∈ V) (m : z ∈ V) (z0 : z ≠ 0) : ∃ u ∈ V, u ≠ 0 ∧ ∃ k : ℤ, |k| ≤ 1 ∧ H *ᵥ u = (k : ℂ) • u :=
  by_contra fun c => z0 (Submodule.span_le (p := ⊥).2 (fun u b => by_contra fun u0 => c ⟨u, b.1, u0, b.2⟩) (invariant_le_span_small_eigenvectors h i m))
theorem wt (c : H * B = B * H) {κ : ℤ} (e : ∀ u (k : ℤ), u ≠ 0 → |k| ≤ 1 → B *ᵥ u = a • u → H *ᵥ u = (k : ℂ) • u → k = κ)
    (m : B *ᵥ z = a • z) : H *ᵥ z = (κ : ℂ) • z :=
  (invariant_le_span_small_eigenvectors h (commuting_preserves_eigenspace c a)).trans (Submodule.span_le (p := eval_sum_smul_basis H κ).2 fun u ⟨b, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ => (eq_or_ne u 0).elim
    (fun u0 => u0 ▸ zero_mem _) fun u0 => e u k u0 shifted_commutator_sandwich_eq_zero b mul_106 ▸ mul_106) m
theorem power_series_evaluation (e : IntegralMatrixHypotheses H a) : ∃ k : ℤ, |k| ≤ 1 ∧ a = k := by
  obtain ⟨z, z0, e⟩ := e
  obtain ⟨u, b, u0, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_small_weight_eigenvector h (commuting_preserves_eigenspace rfl a) e z0
  exact ⟨k, shifted_commutator_sandwich_eq_zero, smul_left_injective ℂ u0 ((show H *ᵥ u = _ from b).symm.trans mul_106)⟩
theorem charpoly_root_mul_cases (c : H * B = B * H) (m : a ∈ (H * B).charpoly.roots) : a = 0 ∨ IntegralMatrixHypotheses B a ∨ IntegralMatrixHypotheses B (-a) := by
  obtain ⟨v, v0, wed_100⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ a).symm.trans (isRoot_of_mem_roots m))
  rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at wed_100
  obtain ⟨u, b : (H * B) *ᵥ u = a • u, u0, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_small_weight_eigenvector h (commuting_preserves_eigenspace (B := H * B) (by rw [mul_assoc, c]) a) wed_100.symm v0
  rw [c, ← mulVec_mulVec, mul_106, mulVec_smul] at b
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = -1 := by have := abs_le.1 shifted_commutator_sandwich_eq_zero; omega
  · exact .inl (by simpa [u0] using b.symm)
  · exact .inr (.inl ⟨u, u0, by simpa using b⟩)
  · exact .inr (.inr ⟨u, u0, by simpa [neg_eq_iff_eq_neg] using b⟩)
theorem scaled_piece_mem_homogeneous_image (c : H * B = B * H) {R : Subring ℂ} (e : ∀ a, IntegralMatrixHypotheses B a → a ∈ R) : (H * B).trace ∈ R := by
  rw [trace_eq_sum_roots_charpoly]
  exact multiset_sum_mem _ fun a m => (charpoly_root_mul_cases h c m).elim (· ▸ zero_mem _) fun b => b.elim (e a) fun b => neg_mem_iff.1 (e _ b)
theorem translated_fraction_normalization (h' : B * B * B = B) (c : H * B = B * H) : ∃ t : ℤ, |t| ≤ n ∧ (H * B).trace = t := by
  have k : ∀ a, IntegralMatrixHypotheses B a → ‖a‖ ≤ 1 := fun a e => by
    obtain ⟨k, shifted_commutator_sandwich_eq_zero, rfl⟩ := power_series_evaluation h' e
    rw [Complex.norm_intCast]; exact_mod_cast shifted_commutator_sandwich_eq_zero
  obtain ⟨t, e⟩ := Subring.mem_bot.1 (scaled_piece_mem_homogeneous_image h c (R := ⊥) fun a e => let ⟨k, _, b⟩ := power_series_evaluation h' e; b ▸ intCast_mem _ k)
  have : ‖(t : ℂ)‖ ≤ n := by
    rw [e, trace_eq_sum_roots_charpoly]
    refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 (Multiset.forall_mem_map_iff.2 fun a m =>
      (charpoly_root_mul_cases h c m).elim (fun b => by simp [b]) fun b => b.elim (k a) fun b => norm_neg a ▸ k _ b)).trans ?_)
    simpa using card_roots' (H * B).charpoly
  rw [Complex.norm_intCast] at this
  exact ⟨t, by exact_mod_cast this, e.symm⟩
end
theorem symmetric_lift_of_box {ι : Type} {F : ι → Matrix (Fin n) (Fin n) ℂ} (h : ∀ i, F i * F i * F i = F i) (c : ∀ i j, F i * F j = F j * F i)
    (l : List ι) : ∀ {V : Submodule ℂ (Fin n → ℂ)} {z}, (∀ i, ∀ v ∈ V, F i *ᵥ v ∈ V) → z ∈ V → z ≠ 0 →
      ∃ u ∈ V, u ≠ 0 ∧ ∀ i ∈ l, ∃ k : ℤ, |k| ≤ 1 ∧ F i *ᵥ u = (k : ℂ) • u := by
  induction l with
  | nil => exact fun _ m z0 => ⟨_, m, z0, nofun⟩
  | cons i l ih =>
    intro V z s m z0
    obtain ⟨u, b, u0, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_small_weight_eigenvector (h i) (s i) m z0
    obtain ⟨w, b', wei_121, e⟩ := ih (V := V ⊓ eval_sum_smul_basis (F i) k) (fun j v x => ⟨s j v x.1, commuting_preserves_eigenspace (c j i) _ v x.2⟩) ⟨b, mul_106⟩ u0
    exact ⟨w, b'.1, wei_121, List.forall_mem_cons.2 ⟨⟨k, shifted_commutator_sandwich_eq_zero, b'.2⟩, e⟩⟩
theorem valuation_aeval_le_one_and_ev (e : B *ᵥ z = a • z) (P : ℂ[X]) : aeval B P *ᵥ z = P.eval a • z := by
  induction P using Polynomial.induction_on with
  | C c => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add P Q p q => simp [add_mulVec, add_smul, p, q]
  | monomial k c p => rw [pow_succ, ← mul_assoc, map_mul, ← mulVec_mulVec, aeval_X, e, mulVec_smul, p,
      eval_mul (q := X), eval_X, smul_smul, mul_comm]
theorem aeval_matrix_map {R : Type} [CommRing R] [Algebra R ℂ] (A : Matrix (Fin n) (Fin n) R) (P : R[X]) :
    aeval (A.map (algebraMap R ℂ)) (P.map (algebraMap R ℂ)) = (aeval A P).map (algebraMap R ℂ) :=
  (aeval_map_algebraMap ℂ _ P).trans (aeval_algHom_apply (Algebra.ofId R ℂ).mapMatrix A P)
theorem polynomial_evaluation_at_exceptional_prime {R : Type} [CommRing R] [Algebra R ℂ] {A : Matrix (Fin n) (Fin n) R} (e : IntegralMatrixHypotheses (A.map (algebraMap R ℂ)) a) {P : R[X]}
    (p : aeval A P = 0) : aeval a P = 0 := by
  obtain ⟨z, z0, e⟩ := e
  have := valuation_aeval_le_one_and_ev e (P.map (algebraMap R ℂ))
  rw [aeval_matrix_map, p, Matrix.map_zero _ (map_zero _), zero_mulVec, eval_map_algebraMap] at this
  exact (smul_eq_zero.1 this.symm).resolve_right z0
theorem valuation_sum_monomials_le_one {A : Matrix (Fin n) (Fin n) ℤ} (e : IntegralMatrixHypotheses (A.map (Int.cast : ℤ → ℂ)) a) : IsIntegral ℤ a :=
  ⟨_, A.charpoly_monic, polynomial_evaluation_at_exceptional_prime (R := ℤ) e A.aeval_self_charpoly⟩
theorem mem_eval_image_iff {A : Matrix (Fin n) (Fin n) ℚ} : a ∈ (minpoly ℚ A).rootSet ℂ ↔ IntegralMatrixHypotheses (A.map (Rat.cast : ℚ → ℂ)) a := by
  rw [mem_rootSet_of_ne (minpoly.ne_zero A.isIntegral)]
  refine ⟨fun e => ?_, fun e => polynomial_evaluation_at_exceptional_prime (R := ℚ) e (minpoly.aeval ℚ A)⟩
  have : ((A.map (algebraMap ℚ ℂ)).charpoly).eval a = 0 := by
    rw [charpoly_map, eval_map_algebraMap]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero A.minpoly_dvd_charpoly e
  obtain ⟨v, v0, wed_100⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ a).symm.trans this)
  rw [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec] at wed_100
  exact ⟨v, v0, wed_100.symm⟩
theorem eq_of_agree_on_eigenvectors {A : Matrix (Fin n) (Fin n) ℚ} (s : (minpoly ℚ A).Separable)
    (e : ∀ (a : ℂ) z, z ≠ 0 → A.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = B *ᵥ z) : H = B := by
  have := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' (A.map (algebraMap ℚ ℂ)))
    (s.map (f := algebraMap ℚ ℂ)).squarefree (by
      rw [aeval_algHom_apply, aeval_matrix_map, minpoly.aeval, Matrix.map_zero _ (map_zero _), map_zero])).iSup_eigenspace_eq_top
  have t : ⊤ ≤ LinearMap.eqLocus H.mulVecLin B.mulVecLin := this.ge.trans (iSup_le fun a z m =>
    (eq_or_ne z 0).elim (· ▸ zero_mem _) fun z0 => e a z z0 (by
      rw [Module.End.mem_eigenspace_iff, toLinAlgEquiv'_apply] at m; exact m))
  exact ext_iff_mulVec.2 fun v => t (Submodule.mem_top (x := v))
theorem polynomial_growth_and_local_extension {A : Matrix (Fin n) (Fin n) ℚ} (s : (minpoly ℚ A).Separable) {R : Subring ℂ} {T : Finset ℂ}
    (hT : ∀ a, IntegralMatrixHypotheses (A.map (Rat.cast : ℚ → ℂ)) a → a ∈ T) (t : ∀ a ∈ T, a ∈ R) (r : ∀ i j, (A i j : ℂ) ∈ R) (q : ℕ) {κ : ℂ → ℤ}
    (e : ∀ (a : ℂ) z, A.map (Rat.cast : ℚ → ℂ) *ᵥ z = a • z → H *ᵥ z = (κ a : ℂ) • z) (i j : Fin n) :
    (∏ a ∈ T, ∏ b ∈ T.erase a, (q * (a - b))) * H i j ∈ R := by
  have k : (∏ a ∈ T, ∏ b ∈ T.erase a, (q * (a - b))) • H = aeval (A.map (Rat.cast : ℚ → ℂ)) (∑ a ∈ T,
      C (κ a * ∏ a' ∈ T.erase a, ∏ b ∈ T.erase a', (q * (a' - b))) * ∏ b ∈ T.erase a, (C (q : ℂ) * (X - C b))) :=
    eq_of_agree_on_eigenvectors s fun a z z0 m => by
      have w := hT a ⟨z, z0, m⟩
      rw [valuation_aeval_le_one_and_ev m, smul_mulVec, e a z m, smul_smul, eval_finsetSum, Finset.sum_eq_single_of_mem a w fun a' _ d => by
        rw [eval_mul, eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨d.symm, w⟩) (by simp)),
        ← Finset.mul_prod_erase _ _ w]
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
      congr 1; ring
  let U := R.matrix.comap (aeval (R := ℂ) (A.map (Rat.cast : ℚ → ℂ))).toRingHom
  have c : ∀ a ∈ R, C a ∈ U := fun a m i j => by
    by_cases d : i = j <;> simp [algebraMap_matrix_apply, d, m]
  have x : X ∈ U := fun i j => by simpa using r i j
  exact (congrArg (· ∈ R) (congrFun₂ k i j)).mpr (sum_mem (S := U) (fun a m => mul_mem (c _ (mul_mem (intCast_mem R _)
    (prod_mem fun a' m' => prod_mem fun b m'' => mul_mem (natCast_mem R q)
      (sub_mem (t _ (Finset.mem_of_mem_erase m')) (t _ (Finset.mem_of_mem_erase m''))))))
    (prod_mem fun b m' => mul_mem (c _ (natCast_mem R q)) (sub_mem x (c _ (t _ (Finset.mem_of_mem_erase m')))))) i j)

def IteratedIdealBounds (q : ℕ) : Subring ℂ where
  carrier := {z | ∃ j : ℕ, IsIntegral ℤ ((q : ℂ) ^ j * z)}
  mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert a.mul b using 1; ring⟩
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by
    convert (((isIntegral_natCast q).pow j).mul a).add (((isIntegral_natCast q).pow i).mul b) using 1; ring⟩
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  neg_mem' := fun ⟨i, a⟩ => ⟨i, by simpa using a.neg⟩
theorem mul_vec_mem_of_symmetry {q : ℕ} (σ : ℂ ≃+* ℂ) (h : a ∈ IteratedIdealBounds q) : σ a ∈ IteratedIdealBounds q := h.imp fun j b => by simpa using map_isIntegral_int σ b
theorem denominator_dvd_support_gap {t : ℚ} {m : ℕ} (h : IsIntegral ℤ ((m : ℂ) * t)) : t.den ∣ m := by
  obtain ⟨u, e⟩ := (IsIntegrallyClosed.isIntegral_iff (K := ℚ) (x := m * t)).1
    ((isIntegral_algebraMap_iff (B := ℂ)).1 (by simpa using h))
  have : (t.den : ℤ) ∣ m * t.num := ⟨u, by
    have : (m : ℚ) * t.num = t.den * u := by rw [show (u : ℚ) = m * t from e, mul_left_comm, Rat.den_mul_eq_num]
    exact_mod_cast this⟩
  exact t.reduced.symm.dvd_of_dvd_mul_right (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.2 this)
theorem factorial_mul_entry_integral {q : ℕ} {t : ℚ} (h : (t : ℂ) ∈ IteratedIdealBounds q) (c : t.den.Coprime q) : t.den = 1 :=
  let ⟨j, b⟩ := h; (c.pow_right j).eq_one_of_dvd (denominator_dvd_support_gap (by exact_mod_cast b))
theorem bounded_generated_family_transfer (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (ex : ∀ ι : K →ₐ[ℚ] ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ a : K, σ a = ι a)
    (m : ∀ i, z i ∈ K) (φ : ℂ →ₗ[ℚ] ℚ) : (fun i => (φ (z i) : ℂ)) ∈ Submodule.span ℂ (Set.range fun σ : ℂ ≃+* ℂ => σ ∘ z) := by
  have := (linearIndependent_algHom_toLinearMap ℚ K ℂ).span_eq_top_of_card_eq_finrank' (by
    rw [AlgHom.card, Module.finrank_linearMap ℚ ℂ K ℂ, Module.finrank_self, mul_one])
  let ε : (K →ₗ[ℚ] ℂ) →ₗ[ℂ] Fin n → ℂ := ⟨⟨fun f i => f ⟨_, m i⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (Submodule.mem_comap (f := ε) (x := Algebra.linearMap ℚ ℂ ∘ₗ φ ∘ₗ K.val.toLinearMap)).1
    (Submodule.span_le.2 ?_ (this.ge trivial))
  rintro _ ⟨ι, rfl⟩
  obtain ⟨σ, e⟩ := ex ι
  exact Submodule.subset_span ⟨σ, funext fun i => e ⟨_, m i⟩⟩
theorem galois_of_embeddings_mem (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] (h : ∀ (ι : K →ₐ[ℚ] ℂ) a, ι a ∈ K) : IsGalois ℚ K :=
  IsGalois.of_card_aut_eq_finrank ℚ K ((Nat.card_eq_of_bijective (fun τ : K ≃ₐ[ℚ] K => K.val.comp τ.toAlgHom)
    ⟨fun _ _ e => AlgEquiv.ext fun a => Subtype.ext (AlgHom.congr_fun e a), fun ι =>
      ⟨AlgEquiv.ofBijective (ι.codRestrict K.toSubalgebra (h ι)) (AlgHom.bijective _), rfl⟩⟩).trans
    (Nat.card_eq_fintype_card.trans (AlgHom.card ℚ K ℂ)))
theorem mem_valuation_subring_of_is_integral (O : ValuationSubring ℂ) {a : ℂ} (h : IsIntegral ℤ a) : a ∈ O :=
  let ⟨b, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ)).1 h.tower_top; e ▸ b.2
theorem val_100 (O : ValuationSubring ℂ) {l : ℕ} (p : l.Prime) (h : O.valuation l < 1) {t : ℤ} (a : O.valuation t < 1) :
    (l : ℤ) ∣ t := by_contra fun d => by
  obtain ⟨u, v, e⟩ := (Nat.prime_iff_prime_int.1 p).coprime_iff_not_dvd.2 d
  have i := fun w : ℤ => (O.valuation_le_one_iff _).2 (intCast_mem O w)
  have := O.valuation.map_add_lt (x := u * l) (y := v * t) (by rw [map_mul]; exact (mul_le_of_le_one_left' (i u)).trans_lt h)
    (by rw [map_mul]; exact (mul_le_of_le_one_left' (i v)).trans_lt a)
  rw [show (u : ℂ) * l + v * t = 1 by exact_mod_cast e, map_one] at this
  exact this.false
theorem exists_common_integral_multiplier {Y : Set ℂ} (f : Y.Finite) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M : ℕ, 0 < M ∧ ∀ a ∈ Y, IsIntegral ℤ (M * a) := by
  choose! y frame_residual hy using fun a m => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h a m)).exists_integral_multiple
  refine ⟨∏ a ∈ f.toFinset, (y a).natAbs, Finset.prod_pos fun a m => Int.natAbs_pos.2 (frame_residual a (f.mem_toFinset.1 m)), fun a m => ?_⟩
  obtain ⟨t, e⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun a => (y a).natAbs) (f.mem_toFinset.2 m)))
  rw [← Int.cast_natCast, e]
  convert (isIntegral_intCast t).mul (hy a m) using 1
  rw [zsmul_eq_mul]; push_cast; ring
theorem eq_or_square_valuation_lt_one {Y : Set ℂ} (f : Y.Finite) (h : ∀ a ∈ Y, IsAlgebraic ℚ a) : ∃ M : ℕ, 0 < M ∧ ∀ a ∈ Y, IsIntegral ℤ (M * a) ∧
    ∀ b ∈ Y, ∀ O : ValuationSubring ℂ, O.valuation (M * b - M * a) < 1 → O.valuation ((M ^ 2 : ℕ) : ℤ) < 1 ∨ b = a := by
  obtain ⟨m, m0, e⟩ := exists_common_integral_multiplier (f.union (f.image2 (fun a b => (b - a)⁻¹) f)) fun a x => x.elim (h a) (by
    rintro ⟨u, u1, w, tez_100, rfl⟩; exact ((h w tez_100).sub (h u u1)).inv)
  refine ⟨m, m0, fun a x => ⟨e a (.inl x), fun b y O v => or_iff_not_imp_right.2 fun d => ?_⟩⟩
  have := (O.valuation_le_one_iff _).2 (mem_valuation_subring_of_is_integral O (e _ (.inr ⟨a, x, b, y, rfl⟩)))
  rw [show (((m ^ 2 : ℕ) : ℤ) : ℂ) = m * (b - a)⁻¹ * (m * b - m * a) by have := sub_ne_zero.2 d; push_cast; field_simp, map_mul]
  exact (mul_le_of_le_one_left' this).trans_lt v
theorem exists_nonarchimedean_approximation {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {ν : AbsoluteValue ℂ ℝ} (nonarchimedean_sum_le_one_mul : IsNonarchimedean ν) {p : ℕ} (p0 : p ≠ 0)
    (p1 : ν p < 1) (h : ∀ a ∈ K, ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, ν (a - q) < ε) :
    ∃ a : K, ν (a - 2) < 1 ∧ ∀ τ : K ≃ₐ[ℚ] K, τ ≠ 1 → ν (τ a - 1) < 1 := by
  have pc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0
  obtain ⟨b, evr_100 : 1 < ν b, blm_100 : ∀ τ : K ≃ₐ[ℚ] K, τ ≠ 1 → ν (τ b) < 1⟩ := AbsoluteValue.exists_one_lt_lt_one_pi_of_not_isEquiv
    (v := fun τ : K ≃ₐ[ℚ] K => ν.comp (K.val.comp τ.toAlgHom).toRingHom.injective)
    (fun τ => ⟨p, Nat.cast_ne_zero.2 p0, ((congrArg ν (map_natCast (K.val.comp τ.toAlgHom) p)).trans_lt p1).ne⟩) (fun τ τ' d e => d (AlgEquiv.ext fun a =>
      Subtype.ext (sub_eq_zero.1 (by_contra fun z => by
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (ν.pos z) p1
        obtain ⟨q, hq⟩ := h _ (τ a).2 _ (pow_pos (ν.pos pc) m)
        have k : ∀ ρ : K ≃ₐ[ℚ] K, ν (ρ ((a - q) / p ^ m)) < 1 ↔ ν (ρ a - q) < ν p ^ m := fun ρ => by
          rw [← div_lt_one (pow_pos (ν.pos pc) m), ← map_pow, ← map_div₀]; simp
        have := (nonarchimedean_sum_le_one_mul _ _).trans_lt (max_lt hq ((ν.map_neg _).trans_lt ((k τ').1 (e.lt_one_iff.1 ((k τ).2 hq)))))
        rw [← sub_eq_add_neg, sub_sub_sub_cancel_right] at this
        exact hm.not_gt this)))) 1
  have k : ∀ x y : ℂ, ν x < ν y → ν y ≤ ν (x + y) := fun x y l => by
    have := nonarchimedean_sum_le_one_mul (-x) (x + y)
    rw [neg_add_cancel_left, ν.map_neg] at this
    exact (le_max_iff.1 this).resolve_left l.not_ge
  have t := evr_100.trans_le (k 1 b (ν.map_one.trans_lt evr_100))
  refine ⟨1 + b / (1 + b), ?_, fun τ d => ?_⟩
  · have : (1 : ℂ) + b ≠ 0 := ν.pos_iff.1 (one_pos.trans t)
    rw [show (((1 + b / (1 + b) : K) : ℂ) - 2) = -(1 + b : ℂ)⁻¹ by push_cast; field_simp; ring, ν.map_neg, map_inv₀]
    exact inv_lt_one_of_one_lt₀ t
  · have := k (τ b) 1 ((blm_100 τ d).trans_eq ν.map_one.symm)
    rw [ν.map_one, add_comm] at this
    rw [show ((τ (1 + b / (1 + b)) : K) : ℂ) - 1 = τ b / (1 + τ b) by simp, map_div₀]
    exact (div_le_self (ν.nonneg _) this).trans_lt (blm_100 τ d)
theorem le_of_le_off_zero {X : ℝ} (h : 2 ≤ X) (c : ℕ) : (c : ℝ) ≤ X ^ c :=
  (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast c.lt_two_pow_self.le).trans (pow_le_pow_left₀ zero_le_two h c)
theorem log_three_mul_bounds {N : ℕ} (h : 0 < N) : 1 ≤ Real.log (3 * N) ∧ Real.log N ≤ Real.log (3 * N) := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast h
  exact ⟨(Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three]), Real.log_le_log (by linarith) (by linarith)⟩
theorem homogeneous_mem_span_of_degree_gt {c b d : ℕ} (g : ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ c → N ≤ (d + 2) ^ b) {G : ℕ → Prop} {A : ℝ} (a : 0 ≤ A)
    (h : ∀ r, 0 < r → ∃ p, G p ∧ 0 < p ∧ ¬ p ∣ r ∧ (p : ℝ) ≤ (A + Real.log r + 2) ^ c) (j : ℕ) :
    j ≤ d + 1 → ∃ s : Finset ℕ, s.card = j ∧ ∀ p ∈ s, G p ∧ 0 < p ∧ p ≤ (⌈A⌉₊ + d + 2) ^ b := by
  induction j with
  | zero => exact fun _ => ⟨∅, rfl, nofun⟩
  | succ j ih =>
    intro l
    obtain ⟨s, rfl, hs⟩ := ih (by omega)
    have tendsto_inv_pow_at_top_zero := Finset.prod_pos (f := id) fun p m => (hs p m).2.1
    obtain ⟨p, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := h _ tendsto_inv_pow_at_top_zero
    refine ⟨insert p s, Finset.card_insert_of_notMem fun m => projection_eq_of_bracket_eq_zero (Finset.dvd_prod_of_mem id m),
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨p1, p2, not_lt.1 fun t => t.not_ge (g _ _ (transpose_mul_form_eq_form_mul.trans (pow_le_pow_left₀ ?_ ?_ c)))⟩, hs⟩⟩
    · have := Real.log_natCast_nonneg (∏ i ∈ s, id i); linarith
    · have := Real.log_le_log (Nat.cast_pos.2 tendsto_inv_pow_at_top_zero) (Nat.cast_le.2 ((Finset.prod_le_pow_card s id p fun q m =>
        ((hs q m).2.2.trans t.le)).trans (Nat.pow_le_pow_right p2 (show s.card ≤ d by omega))))
      rw [Nat.cast_pow, Real.log_pow] at this
      push_cast at this ⊢
      nlinarith [log_three_mul_bounds p2, Nat.le_ceil A, Nat.cast_nonneg (α := ℝ) d]
end finite_scale_index.analytic_polynomial_data_condition_1
