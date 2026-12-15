module
public import P.TorsionMatrixProductTransfer_M39681
public import P.FrameInertiaAtIntegralJ_M18155
public import P.TorsionMatrixCocycleUpToSign_M58005
public import P.UniformizationEqOfPeriod_M78313
public import P.ExistsConjugatePrescribedLocalFactors_M77969
public import P.PrescribedLocalFactorsBound_M86686

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private def iterate_embedding (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) : F →+* L :=
  ((s ^ n : L ≃ₐ[ℚ] L) : L →+* L).comp a

omit [NumberField F] in
private lemma iterate_embedding_zero (s : L ≃ₐ[ℚ] L) (a : F →+* L) : iterate_embedding s a 0 = a := by
  ext x; simp [iterate_embedding]

omit [NumberField F] in
private lemma comp_iterate_embedding (s : L ≃ₐ[ℚ] L) (a : F →+* L) (n : ℕ) :
    (s : L →+* L).comp (iterate_embedding s a n) = iterate_embedding s a (n + 1) := by
  ext x; simp [iterate_embedding, pow_succ']

private lemma exists_bounded_embedding_period {d : ℕ} (hd : finrank ℚ F ≤ d) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ iterate_embedding s a m = a := by
  have key : ∀ i j : ℕ, i < j → iterate_embedding s a i = iterate_embedding s a j → iterate_embedding s a (j - i) = a := by
    intro i j hij h
    ext x
    have hx := congrArg (fun g : F →+* L => g x) h
    simp only [iterate_embedding, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply] at hx ⊢
    rw [show j = i + (j - i) by omega, pow_add, AlgEquiv.mul_apply] at hx
    exact ((s ^ i).injective hx).symm
  have hcard : Fintype.card (F →+* L) < Fintype.card (Fin (d + 1)) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, Nat.card_congr (RingHom.equivRatAlgHom F L)]
    exact Nat.lt_succ_of_le ((card_algHom_le_finrank ℚ F L).trans hd)
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (d + 1) => iterate_embedding s a i) hcard
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact ⟨j - i, by omega, by omega, key i j hlt h⟩
  · exact ⟨i - j, by omega, by omega, key j i hlt h.symm⟩

private lemma inertia_pow_preserves_residue {w : HeightOneSpectrum (𝓞 L)} {s : L ≃ₐ[ℚ] L}
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (n : ℕ) :
    ∀ x, w.valuation L x ≤ 1 → w.valuation L ((s ^ n) x - x) < 1 := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    have h1 := ih x hx
    have h2 : w.valuation L ((s ^ n) x) ≤ 1 := by
      rw [show (s ^ n) x = ((s ^ n) x - x) + x by ring]
      exact Valuation.map_add_le _ h1.le hx
    rw [show (s ^ (n + 1)) x - x = (s ((s ^ n) x) - (s ^ n) x) + ((s ^ n) x - x) by
      rw [pow_succ', AlgEquiv.mul_apply]; ring]
    exact Valuation.map_add_lt _ (hs _ h2) h1

private lemma prod_reverse_succ {M : Type*} [Monoid M] (g : ℕ → M) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 1) => g (n + 1 - 1 - i)).prod =
      g n * (List.ofFn fun i : Fin n => g (n - 1 - i)).prod := by
  have h : ∀ i : Fin n, n + 1 - 1 - ((i.succ : Fin (n + 1)) : ℕ) = n - 1 - i := fun i => by
    simp only [Fin.val_succ]; omega
  rw [List.ofFn_succ, List.prod_cons]
  congr 2
  exact List.ofFn_inj.mpr (funext fun i => congrArg g (h i))

private lemma prescribed_local_factors_one (τ : ℍ) : PrescribedLocalFactors 1 τ τ := ⟨by simp, by simp⟩

private lemma det_mod_prime_ne_zero {X : Matrix (Fin 2) (Fin 2) ℤ} (h0 : 0 < X.det) (hlt : X.det < p) :
    (X.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
  rw [show X.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X from rfl,
    ← RingHom.map_det, eq_intCast, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have := Int.le_of_dvd h0 hdvd
  omega

theorem local_comparison_of_large_prime {B : ℕ → ℕ} (hB : elliptic_bound_condition B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv_1 W ≠ 0) (hj' : jInv_1 W ≠ 1728) (commute_adjoin_of_commute_pow : weierstrass_curve_condition_1 W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (h_monic_25 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (h_le_5730 : PrescribedLocalFactors X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, PrescribedLocalFactors X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L) (hw : finite_place_order w (6 * p : L) = 0)
    (h_loc_11716 : 0 ≤ finite_place_order w (a (jInv_1 W))) (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1)
    (hsab : (s : L →+* L).comp a = b) :
    ∃ m, 1 ≤ m ∧ m ≤ d ∧ is_scalar_matrix (((X₀.map ((↑) : ℤ → ZMod p)).adjugate * f.S s a) ^ (6 * m)) := by
  set e := iterate_embedding s a with he
  have e0 : e 0 = a := iterate_embedding_zero s a
  have etale_comp_2 : ∀ n, (s : L →+* L).comp (e n) = e (n + 1) := fun n => comp_iterate_embedding s a n
  have e1 : e 1 = b := by
    have h := etale_comp_2 0
    rw [e0, hsab] at h
    exact h.symm
  have h_loc_22289 : ∀ i, ∀ α : ℂ, (∀ ω ∈ (period_pair_of_tau (f.τ (e i))).lattice, α * ω ∈ (period_pair_of_tau (f.τ (e i))).lattice) →
      ∃ n : ℤ, α = n := fun i _ hα => lattice_endomorphism_is_integer f hΔ commute_adjoin_of_commute_pow (e i) hα
  have h_mem_2460 : ∀ i, ∃ X, PrescribedLocalFactors X (f.τ (e i)) (f.τ (e (i + 1))) := by
    intro i
    induction i with
    | zero => exact ⟨X₀, by rw [e0, zero_add, e1]; exact h_le_5730⟩
    | succ i ih =>
      have h := exists_conjugate_prescribed_local_factors f hΔ s _ _ ih
      rwa [etale_comp_2, etale_comp_2] at h
  choose G hG h_loc_3346 using fun i => exists_cyclic_generator_of_non_cm (h_loc_22289 i) (h_mem_2460 i)
  let Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ := fun i => if i = 0 then X₀ else G i
  have int_109 : ∀ i, PrescribedLocalFactors (Z i) (f.τ (e i)) (f.τ (e (i + 1))) ∧
      ∀ X, PrescribedLocalFactors X (f.τ (e i)) (f.τ (e (i + 1))) → ∃ k : ℤ, X = k • Z i := by
    intro i
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [Z, ite_true, e0, zero_add, e1]
      exact ⟨h_le_5730, hgen⟩
    · simp only [Z, hi, ite_false]
      exact ⟨hG i, h_loc_3346 i⟩
  let Y : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => (Z i).map ((↑) : ℤ → ZMod p)
  let T : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) := fun i => f.S s (e i)
  have hY : ∀ i, (Y i).det ≠ 0 := by
    intro i
    have hle := prescribed_local_factors_bound hB f hΔ commute_adjoin_of_commute_pow hd (e i) (e (i + 1)) (int_109 i).1 (int_109 i).2
    refine det_mod_prime_ne_zero (int_109 i).1.1 ?_
    have : (B (60 * d ^ 2) : ℤ) < p := by exact_mod_cast (by omega : B (60 * d ^ 2) < p)
    omega
  have hT : ∀ i, (T i).det ≠ 0 := fun i => frame_det_ne_zero f s (e i)
  have h_mem_1283 : ∀ i, ∃ k : ℤ, T (i + 1) * Y i = (k : ZMod p) • (Y (i + 1) * T i) := by
    intro i
    have h1 := (int_109 (i + 1)).1
    have h2 := (int_109 (i + 1)).2
    rw [← etale_comp_2, ← etale_comp_2] at h1 h2
    obtain ⟨k, hk⟩ := galois_transport_local_factors f hΔ hj hj' hp s (e i) (e (i + 1)) (int_109 i).1 h2
    exact ⟨k, hk⟩
  choose k hk using h_mem_1283
  obtain ⟨m, hm1, h_le_3771, hem⟩ := exists_bounded_embedding_period hd s a
  refine ⟨m, hm1, h_le_3771, ?_⟩
  have h_exists_185 : ∀ n, PrescribedLocalFactors (List.ofFn fun i : Fin n => Z (n - 1 - i)).prod (f.τ (e 0)) (f.τ (e n)) := by
    intro n
    induction n with
    | zero => simpa using prescribed_local_factors_one (f.τ (e 0))
    | succ n ih =>
      rw [prod_reverse_succ Z n]
      exact prescribed_local_factors_mul ih (int_109 n).1
  have height_bound_prod : is_scalar_matrix (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod := by
    have hc := h_exists_185 m
    rw [show e m = e 0 from hem.trans e0.symm] at hc
    obtain ⟨c, hc⟩ := period_endomorphism_eq_scalar (h_loc_22289 0) hc
    refine ⟨(c : ZMod p), ?_⟩
    have is_unit_of_matrix_base_change : (List.ofFn fun i : Fin m => Y (m - 1 - i)).prod =
        (Int.castRingHom (ZMod p)).mapMatrix (List.ofFn fun i : Fin m => Z (m - 1 - i)).prod := by
      rw [map_list_prod, List.map_ofFn]
      rfl
    rw [is_unit_of_matrix_base_change, hc, RingHom.mapMatrix_apply]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hS : ∀ n, 1 ≤ n → ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S (s ^ n) a = ε • (List.ofFn fun i : Fin n => T (n - 1 - i)).prod := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨1, Or.inl rfl, by simp [T, e0]⟩
    | succ n hn ih =>
      obtain ⟨ε, hε, h_arg_13893⟩ := ih
      obtain ⟨δ, hδ, h_le_3439⟩ := torsion_matrix_cocycle_up_to_sign f hj hj' hp s (s ^ n) a
      refine ⟨δ * ε, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp
      · rw [pow_succ', h_le_3439, prod_reverse_succ T n, h_arg_13893, mul_smul_comm, smul_smul]
        rfl
  have hP : is_scalar_matrix ((List.ofFn fun i : Fin m => T (m - 1 - i)).prod ^ 6) := by
    obtain ⟨ε, hε, h_arg_13893⟩ := hS m hm1
    have h_loc_17930 := frame_inertia_at_integral_j f hp w (s ^ m) a hem hw h_loc_11716 (inertia_pow_preserves_residue hs m)
    rw [h_arg_13893, smul_pow] at h_loc_17930
    rcases hε with rfl | rfl
    · simpa using h_loc_17930
    · simpa [show ((-1 : ZMod p)) ^ 6 = 1 by norm_num] using h_loc_17930
  have hrel : ∀ i, i + 1 < m → T (i + 1) * Y i = (k i : ZMod p) • (Y (i + 1) * T i) := fun i _ => hk i
  have := torsion_matrix_product_transfer m T Y (fun i => (k i : ZMod p)) hT hY hrel height_bound_prod hP
  simpa [Y, Z, T, e0] using this

end Corollaries_1.SubspaceDegree
