module
public import P.UltrafilterBoxFamily_M11172
public import P.SpecializationComparison_M44924
import P.FgAdjoinAndIsTranscendenceBasis_M56140
import P.AevalSpecialise_M69208

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace archimedean_bound_of_growth_duality
open MvPolynomial w_arith.V.EffectiveForm_1

theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))

theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (prime_power_window_bounds_1 hG) d _

theorem twice_succ_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h1 : 2 * b + 2 ≤ (b + 2) ^ 2 := by nlinarith
  exact h1.trans ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ b + 2)).trans (hG.2 b))

private theorem eval_sum_base_change_derivations {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem generating_point_derivation {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.GeneratingPointData o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value_1 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [eval_sum_base_change_derivations, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.value_eq_sum_over_extensions, HomogeneousCoefficientSystem.value_1, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 2 y 1 := by
  refine ⟨X none - 1, fun h => ?_, (degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (bounded_of_variable_or_constant 1), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 1 y 0 :=
  ⟨X none, X_ne_zero _, degree_coeff_bound_variable _, by simp⟩

theorem specialization_of_effective_coset {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {g m : ℕ} {k : Type} [Field k] [NumberField k]
    {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
    (hD : effective_coset_condition_1 g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.GeneratingPointData o ξ) {a : Fin Φ.n → Fin ω.g}
    (ha : ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) {T : Finset (Fin (r + 1))}
    (hT : IsTranscendenceBasis ℚ (fun t : T => ξ t)) (hm : g ≤ m) (hξ : ∀ l, Alg_102 m (fun t : T => ξ t) (ξ l))
    (i : Fin Φ.n) (l : Fin (r + 1)) : Alg_102 (G^[10] m) (fun t : T => ξ t) (Φ.D i (ξ l)) := by
  classical
  obtain ⟨h_mem_1466, h_loc_22492, -, -, -, -, -, h_loc_4808, -⟩ := hL
  set y : T → K := fun t => ξ t with hy
  let E : FinitelyIndexedField := { K := K, τ := T, y := y, indep := hT.1 }
  have height_linear_forms_le : ∀ {i j : ℕ} {x : K}, i ≤ j → Alg_102 (G^[i] m) y x → Alg_102 (G^[j] m) y x :=
    fun hij h => h.mono (maj_100 hG hij m)
  have exists_square_parameter_configuration : ∀ {i : ℕ} {x : K}, Alg_102 (G (G^[i] m)) y x → Alg_102 (G^[i + 1] m) y x := fun h => by
    rwa [Function.iterate_succ_apply']
  have h_loc_21209 : r + 1 ≤ g := hD.2.2.2.1
  have h_loc_25005 : Fintype.card T ≤ m := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    rw [Fintype.card_coe]
    omega
  have h_le_6811 : ∀ i, m ≤ G^[i] m := fun i => Function.id_le_iterate_of_id_le (prime_power_window_bounds_1 hG) i m
  have h2 : 2 ≤ G m := le_trans (by omega) (twice_succ_le_prime_power_window hG m)
  have hθ : Alg_102 g y (algebraMap k K θ) := by
    obtain ⟨μ, hμ0, h_loc_15469, h_arg_11062⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, h_loc_15469.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
      rw [h_arg_11062, map_zero] at h
      exact h.symm
  obtain ⟨b, hb⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (E := ℚ) (C := K) (K := K) hT
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ (D : Derivation ℚ K K) x, D x = ∑ t, D (y t) * b t x := by
    intro D x
    have hr : ∀ s, b.repr D s = D (y s) := by
      intro s
      have h := congrArg (fun D' : Derivation ℚ K K => D' (y s)) (b.sum_repr D)
      simp only [eval_sum_base_change_derivations, Derivation.smul_apply, smul_eq_mul, hb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h
    conv_lhs => rw [← b.sum_repr D]
    simp only [eval_sum_base_change_derivations, Derivation.smul_apply, smul_eq_mul, hr]
  have h_mem_1699 : ∀ t l, Alg_102 (G^[2] m) y (b t (ξ l)) := by
    intro t l
    refine exists_square_parameter_configuration (h_loc_4808 E (G m) (b t) (ξ l) ⟨(h_loc_25005.trans (h_le_6811 1)), (h_loc_25005.trans (h_le_6811 1)), fun s => ?_⟩
      ((hξ l).mono (h_le_6811 1)))
    change Alg_102 (G m) y (b t (y s))
    rw [hb]
    split_ifs
    · exact (alg_103 y).mono h2
    · exact (zero_alg_of_size y).mono (by omega)
  let M : Matrix (Fin Φ.n) T K := fun j t => ω.value_1 (a j) o ξ (b t)
  have hM : ∀ j t, Alg_102 (G^[3] m) y (M j t) := by
    intro j t
    choose q hq hqc using fun l => hD.2.2.2.2.2.2.2 (a j) o l
    let h_loc_4880 : Option (Fin (r + 1)) → K := fun o' => o'.elim (algebraMap k K θ) ξ
    have hc : ∀ l, aeval ξ (ω.c (a j) o l) = aeval h_loc_4880 (q l) := fun l => by
      rw [GeneratedCotangent_1.aeval_specialize_none θ (q l) h_loc_4880 rfl, hqc l]
      rfl
    let w : Option (Fin (r + 1)) ⊕ Fin (r + 1) → K := Sum.elim h_loc_4880 fun l => b t (ξ l)
    let P : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ := ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
    have hP : Bounded_1 (G^[2] m) P := by
      have h := Bounded_1.pol_100 Finset.univ (fun l => rename Sum.inl (q l) *
        (X (Sum.inr l) : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ))
        (fun l _ => ((hq l).rename Sum.inl).mul (degree_coeff_bound_variable _))
      refine h.mono ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have continuous_matrix_eq : G m ≤ G^[2] m := by simpa using maj_100 hG (by omega : 1 ≤ 2) m
      have := twice_succ_le_prime_power_window hG m
      omega
    have hx : M j t = aeval w P := by
      simp only [M, P, HomogeneousCoefficientSystem.value_1, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc l]
      rfl
    refine exists_square_parameter_configuration ((h_loc_22492 E (G^[2] m) _).1 w (M j t) (fun v => ?_)
      ⟨P, 1, hP, bounded_of_variable_or_constant _, by simp, by rw [map_one, one_mul, hx]⟩)
    rcases v with (_ | l) | l
    · exact hθ.mono (hm.trans (h_le_6811 2))
    · exact (hξ l).mono (h_le_6811 2)
    · exact h_mem_1699 t l
  let N : Matrix T (Fin Φ.n) K := fun t i => Φ.D i (ξ t)
  have com_102 : ∀ (D : Derivation k K K) j, ω.value_1 (a j) o ξ D = ∑ t, M j t * D (y t) := by
    intro D j
    have hx : ∀ x, D x = ∑ t, D (y t) * b t x := fun x => parabolic_lie_automorphism_exp_of_nilpotent_ad (D.restrictScalars ℚ) x
    calc ω.value_1 (a j) o ξ D = ∑ l', aeval ξ (ω.c (a j) o l') * ∑ t, D (y t) * b t (ξ l') :=
          Finset.sum_congr rfl fun l' _ => by rw [hx (ξ l')]
      _ = ∑ t, M j t * D (y t) := by
          simp only [M, HomogeneousCoefficientSystem.value_1, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l' _ => by ring
  have hMN : M * N = 1 := by
    ext j i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := com_102 (Φ.D i') j
    rw [Φ.value_eq_sum_over_extensions, ha] at h
    rw [← h]
    by_cases hij : i' = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hNM : N * M = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨v, wed_100⟩ := IntegralExtensions_2.specialization_comparison (E := ℚ) (C := k) (K := K) (b t) fun f =>
      IntegralExtensions_2.derivation_zero_of_algebraic_3 (b t) (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
    have hvb : (⇑v : K → K) = ⇑(b t) := funext wed_100
    have hrep : ∀ j, Φ.D.repr v j = M j t := by
      intro j
      have h := generating_point_derivation Φ v (a j)
      simp only [ha, apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h
      rw [← h]
      change ω.value_1 (a j) o ξ v = ω.value_1 (a j) o ξ (b t)
      rw [hvb]
    have hvx : v (ξ s) = ∑ j, M j t * Φ.D j (ξ s) := by
      conv_lhs => rw [← Φ.D.sum_repr v]
      simp only [eval_sum_base_change_derivations, Derivation.smul_apply, smul_eq_mul, hrep]
    rw [wed_100] at hvx
    change b t (y s) = _ at hvx
    rw [hb] at hvx
    simp only [N]
    rw [show (∑ j, Φ.D j (ξ s) * M j t) = ∑ j, M j t * Φ.D j (ξ s) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, ← hvx]
    by_cases hst : s = t
    · subst hst
      simp
    · simp [hst, Ne.symm hst]
  have hcard : Fintype.card T = Φ.n := by
    let f : (T → K) ≃ₗ[K] (Fin Φ.n → K) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one]) (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  let e : Fin Φ.n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let M' : Matrix (Fin Φ.n) (Fin Φ.n) K := M.submatrix id e
  have h_loc_12539 : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have dif_105 : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse h_loc_12539
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv h_loc_12539, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  have h_le_1754 : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin, ← hcard]
    exact h_loc_25005.trans (h_le_6811 3)
  have h3 : 2 ≤ G^[3] m := h2.trans (by simpa using maj_100 hG (by omega : 1 ≤ 3) m)
  have hM' : ∀ (A : Matrix (Fin Φ.n) (Fin Φ.n) K), (∀ j j', A j j' = M' j j' ∨ A j j' = 0 ∨ A j j' = 1) →
      Alg_102 (G^[4] m) y A.det := by
    intro A hA
    refine exists_square_parameter_configuration ((h_loc_22492 E (G^[3] m) (Fin Φ.n)).2 A h_le_1754 fun j j' => ?_)
    rcases hA j j' with h | h | h <;> rw [h]
    · exact hM j (e j')
    · exact (zero_alg_of_size y).mono (by omega)
    · exact (alg_103 y).mono h3
  have h_loc_24195 : ∀ t, Alg_102 (G^[6] m) y (N t i) := by
    intro t
    rw [hN t]
    have hd := hM' M' fun j j' => Or.inl rfl
    have hu := hM' (M'.updateRow i (Pi.single (e.symm t) 1)) fun j j' => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have hinv := exists_square_parameter_configuration (h_mem_1466 E (G^[4] m) _ _ hd hd).2.2.2.1
    exact exists_square_parameter_configuration (h_mem_1466 E (G^[5] m) _ _ hinv (height_linear_forms_le (by omega) hu)).2.1
  refine height_linear_forms_le (by omega : 7 ≤ 10) (exists_square_parameter_configuration (h_loc_4808 E (G^[6] m) ((Φ.D i).restrictScalars ℚ) (ξ l)
    ⟨h_loc_25005.trans (h_le_6811 6), h_loc_25005.trans (h_le_6811 6), fun s => h_loc_24195 s⟩ ((hξ l).mono (h_le_6811 6))))

end archimedean_bound_of_growth_duality
end Corollaries_1.LogCotangent_1
