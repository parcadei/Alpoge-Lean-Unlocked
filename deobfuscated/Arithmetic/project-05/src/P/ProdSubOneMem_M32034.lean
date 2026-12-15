module
public import P.AuxiliaryCondition_M10469

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

section
variable {L : Type} [Field L] [NumberField L]

def galois_difference_ideal (w : IntegralFieldRealization L) (γ : L ≃ₐ[ℚ] L) : Ideal (𝓞 L) :=
  w.asIdeal.comap (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L)

theorem mem_conjugate_ideal_iff {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} {x : 𝓞 L} :
    x ∈ galois_difference_ideal w γ ↔ RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal := Iff.rfl

theorem map_mem_prime_power {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} {n : ℕ} {x : 𝓞 L}
    (hx : x ∈ galois_difference_ideal w γ ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  Ideal.mem_comap.mp (Ideal.le_comap_pow (RingOfIntegers.mapAlgEquiv γ : 𝓞 L →+* 𝓞 L) n hx)

theorem map_alg_equiv_symm_cancel (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ.symm x) = x :=
  RingOfIntegers.ext (γ.apply_symm_apply (x : L))

theorem map_alg_equiv_symm_apply (γ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    RingOfIntegers.mapAlgEquiv γ.symm (RingOfIntegers.mapAlgEquiv γ x) = x :=
  RingOfIntegers.ext (γ.symm_apply_apply (x : L))

theorem prime_conjugate_ideal (w : IntegralFieldRealization L) (γ : L ≃ₐ[ℚ] L) : Prime (galois_difference_ideal w γ) := by
  haveI := w.isPrime
  refine Ideal.prime_of_isPrime ?_ (Ideal.comap_isPrime _ _)
  intro hbot
  obtain ⟨z, hz, h_loc_8439⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have h1 : RingOfIntegers.mapAlgEquiv γ.symm z ∈ galois_difference_ideal w γ := by
    rw [mem_conjugate_ideal_iff, map_alg_equiv_symm_cancel]; exact hz
  rw [hbot, Ideal.mem_bot] at h1
  apply h_loc_8439
  rw [← map_alg_equiv_symm_cancel γ z, h1, map_zero]

theorem map_mem_ideal_pow_1 {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} (h : galois_difference_ideal w γ = w.asIdeal)
    {n : ℕ} {x : 𝓞 L} (hx : x ∈ w.asIdeal ^ n) : RingOfIntegers.mapAlgEquiv γ x ∈ w.asIdeal ^ n :=
  map_mem_prime_power (by rw [h]; exact hx)

theorem inverse_fixes_ideal {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} (h : galois_difference_ideal w γ = w.asIdeal) :
    galois_difference_ideal w γ.symm = w.asIdeal := by
  ext x
  rw [mem_conjugate_ideal_iff]
  nth_rewrite 1 [← h]
  rw [mem_conjugate_ideal_iff, map_alg_equiv_symm_cancel]

theorem int_valuation_le_of_mem_pow (w : IntegralFieldRealization L) {a b : 𝓞 L} (ha : a ≠ 0)
    (h : ∀ n : ℕ, a ∈ w.asIdeal ^ n → b ∈ w.asIdeal ^ n) : w.intValuation b ≤ w.intValuation a := by
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := (WithZero.exp_log (w.intValuation_ne_zero a ha)).symm
  set m := WithZero.log (w.intValuation a)
  have hm : m ≤ 0 := by
    have := w.intValuation_le_one a
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    exact this
  have hn : (-((-m).toNat : ℤ)) = m := by omega
  have hle : w.intValuation a ≤ WithZero.exp (-((-m).toNat : ℤ)) := by rw [hn, ← parabolic_lie_automorphism_exp_of_nilpotent_ad]
  have hb := (w.intValuation_le_pow_iff_mem b _).mpr (h _ ((w.intValuation_le_pow_iff_mem a _).mp hle))
  rw [hn, ← parabolic_lie_automorphism_exp_of_nilpotent_ad] at hb
  exact hb

theorem weighted_matrix_condition_of_fixed_ideal {w : IntegralFieldRealization L} {γ : L ≃ₐ[ℚ] L} (h : galois_difference_ideal w γ = w.asIdeal) : weighted_witt_matrix_condition w γ := by
  have hint : ∀ a : 𝓞 L, w.intValuation (RingOfIntegers.mapAlgEquiv γ a) = w.intValuation a := by
    intro a
    by_cases ha : a = 0
    · rw [ha, map_zero]
    have ha' : RingOfIntegers.mapAlgEquiv γ a ≠ 0 := by
      intro h0
      apply ha
      rw [← map_alg_equiv_symm_apply γ a, h0, map_zero]
    refine le_antisymm (int_valuation_le_of_mem_pow w ha fun n hn =>
      map_mem_ideal_pow_1 h hn) (int_valuation_le_of_mem_pow w ha' fun n hn => ?_)
    rw [← map_alg_equiv_symm_apply γ a]
    exact map_mem_ideal_pow_1 (inverse_fixes_ideal h) hn
  intro y
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have e1 : ∀ c : 𝓞 L, γ (algebraMap (𝓞 L) L c) = algebraMap (𝓞 L) L (RingOfIntegers.mapAlgEquiv γ c) :=
    fun _ => rfl
  rw [map_div₀, e1, e1, map_div₀, map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap,
    w.valuation_of_algebraMap, w.valuation_of_algebraMap, hint, hint]

theorem exists_ideal_pow_domain (w : IntegralFieldRealization L) {q : ℕ} (hq : q ≠ 0) (N : ℤ) :
    ∃ M : ℕ, ∀ x : 𝓞 L, x ∈ w.asIdeal ^ M → domain_vector_condition w q N (x : L) := by
  have wed_100 : w.valuation L ((q : L) ^ N) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hq))
  refine ⟨(WithZero.log (w.valuation L ((q : L) ^ N))).natAbs, fun x hx => ?_⟩
  unfold domain_vector_condition
  rw [show (x : L) = algebraMap (𝓞 L) L x from rfl, w.valuation_of_algebraMap,
    ← WithZero.exp_log wed_100]
  refine ((w.intValuation_le_pow_iff_mem x _).mpr hx).trans (WithZero.exp_le_exp.mpr ?_)
  rcases Int.natAbs_eq (WithZero.log (w.valuation L ((q : L) ^ N))) with h | h <;> omega

theorem prod_sub_one_mem {R κ : Type} [CommRing R] (I : Ideal R) (s : Finset κ) (f : κ → R)
    (h : ∀ k ∈ s, f k - 1 ∈ I) : (∏ k ∈ s, f k) - 1 ∈ I := by
  rw [← Ideal.Quotient.eq, map_prod, map_one]
  exact Finset.prod_eq_one fun k hk => by rw [Ideal.Quotient.eq.mpr (h k hk), map_one]

end

theorem dedekind_domain_condition_6 : arithmetic_hypothesis_10 := by
  intro hI L _ _ _ ι _ Φ w q N hq
  classical
  obtain ⟨M, hM⟩ := exists_ideal_pow_domain w hq.1.ne_zero (N : ℤ)
  let Num_100 : (L ≃ₐ[ℚ] L) → Prop := fun γ => ∃ d : L ≃ₐ[ℚ] L, weighted_witt_matrix_condition w d ∧ d (Φ.ρ Φ.i₀) = γ (Φ.ρ Φ.i₀)
  have h_loc_19963 : ∀ γ γ', galois_difference_ideal w γ' = galois_difference_ideal w γ → Num_100 γ' → Num_100 γ := by
    rintro γ γ' hP ⟨d, hd, h_le_6006⟩
    have hδ : galois_difference_ideal w (γ'.symm.trans γ) = w.asIdeal := by
      ext x
      have e1 : RingOfIntegers.mapAlgEquiv (γ'.symm.trans γ) x =
          RingOfIntegers.mapAlgEquiv γ (RingOfIntegers.mapAlgEquiv γ'.symm x) := RingOfIntegers.ext rfl
      rw [mem_conjugate_ideal_iff, e1, ← mem_conjugate_ideal_iff, ← hP, mem_conjugate_ideal_iff, map_alg_equiv_symm_cancel]
    have hk := weighted_matrix_condition_of_fixed_ideal hδ
    refine ⟨d.trans (γ'.symm.trans γ), fun y => ?_, ?_⟩
    · rw [AlgEquiv.trans_apply, hk, hd]
    · rw [AlgEquiv.trans_apply, h_le_6006, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  let S : Finset (Ideal (𝓞 L)) := Finset.univ.image (galois_difference_ideal w)
  have h_mem_1517 : ∀ P ∈ S, Prime (id P) := by
    intro P hP
    obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hP
    exact prime_conjugate_ideal w γ
  obtain ⟨e, he⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) id (fun _ => M) h_mem_1517
    (fun _ _ _ _ h => h) (fun P => if ∃ γ, Num_100 γ ∧ galois_difference_ideal w γ = P.1 then 1 else 0)
  have hmem : ∀ γ, galois_difference_ideal w γ ∈ S := fun γ => Finset.mem_image_of_mem _ (Finset.mem_univ γ)
  have hlo_168 : ∀ γ, Num_100 γ → RingOfIntegers.mapAlgEquiv γ e - 1 ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (galois_difference_ideal w γ) (hmem γ)
    rw [if_pos ⟨γ, hγ, rfl⟩] at h1
    have h2 := map_mem_prime_power h1
    rwa [map_sub, map_one] at h2
  have h_loc_9509 : ∀ γ, ¬ Num_100 γ → RingOfIntegers.mapAlgEquiv γ e ∈ w.asIdeal ^ M := by
    intro γ hγ
    have h1 := he (galois_difference_ideal w γ) (hmem γ)
    rw [if_neg (fun ⟨γ', hγ', hP⟩ => hγ (h_loc_19963 γ γ' hP hγ')), sub_zero] at h1
    exact map_mem_prime_power h1
  let F : ι → Finset (L ≃ₐ[ℚ] L) := fun i => Finset.univ.filter fun γ => γ (Φ.ρ Φ.i₀) = Φ.ρ i
  let y : ι → L := fun i => if ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i then
    algebraMap (𝓞 L) L (∏ γ ∈ F i, RingOfIntegers.mapAlgEquiv γ e) else 0
  have hequiv : ∀ (γ' : L ≃ₐ[ℚ] L) i j, γ' (Φ.ρ i) = Φ.ρ j → γ' (y i) = y j := by
    intro γ' i j hij
    have hji : γ'⁻¹ (Φ.ρ j) = Φ.ρ i := by
      rw [← hij, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · have hj : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        obtain ⟨γ, hγ⟩ := hi
        exact ⟨γ' * γ, by rw [AlgEquiv.mul_apply, hγ, hij]⟩
      simp only [y, if_pos hi, if_pos hj, map_prod]
      refine Finset.prod_nbij' (fun γ => γ' * γ) (fun δ => γ'⁻¹ * δ) ?_ ?_ ?_ ?_ ?_
      · intro γ hγ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
        rw [AlgEquiv.mul_apply, hγ, hij]
      · intro δ hδ
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
        rw [AlgEquiv.mul_apply, hδ, hji]
      · intro γ _
        exact inv_mul_cancel_left γ' γ
      · intro δ _
        exact mul_inv_cancel_left γ' δ
      · intro γ _
        rfl
    · have hj : ¬ ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ j := by
        rintro ⟨δ, hδ⟩
        exact hi ⟨γ'⁻¹ * δ, by rw [AlgEquiv.mul_apply, hδ, hji]⟩
      simp only [y, if_neg hi, if_neg hj, map_zero]
  obtain ⟨a, exists_weighted_homogeneous_monic_relation, ha⟩ := hI L ι Φ y hequiv
  refine ⟨a, exists_weighted_homogeneous_monic_relation, fun i => ⟨fun h_loc_19040 => ?_, fun h_le_8549 => ?_⟩⟩
  · obtain ⟨d, hd, hdi⟩ := h_loc_19040
    have hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i := ⟨d, hdi⟩
    rw [ha i]
    simp only [y, if_pos hi]
    rw [← map_one (algebraMap (𝓞 L) L), ← map_sub]
    refine hM _ (prod_sub_one_mem _ _ _ fun γ hγ => hlo_168 γ ⟨d, hd, ?_⟩)
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    rw [hdi, hγ]
  · rw [ha i]
    by_cases hi : ∃ γ : L ≃ₐ[ℚ] L, γ (Φ.ρ Φ.i₀) = Φ.ρ i
    · simp only [y, if_pos hi]
      refine hM _ ?_
      obtain ⟨γ, hγ⟩ := hi
      have h_mem_239 : γ ∈ F i := by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]; exact hγ
      rw [← Finset.mul_prod_erase _ _ h_mem_239]
      exact Ideal.mul_mem_right _ _ (h_loc_9509 γ fun ⟨d, hd, h_ne_94⟩ => h_le_8549 ⟨d, hd, h_ne_94.trans hγ⟩)
    · simp only [y, if_neg hi]
      unfold domain_vector_condition
      rw [map_zero]
      exact zero_le'

end w_arith.exists_symplectic_action_with_shift.Loc
