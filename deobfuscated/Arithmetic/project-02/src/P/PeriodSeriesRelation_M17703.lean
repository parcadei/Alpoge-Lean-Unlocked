module
public import P.ExistsCommonPolynomialDenominator_M11615

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace number_field_finite_place_condition
variable {G : ℕ → ℕ}

theorem weight_size_bound {τ K : Type} [CommRing K] (y : τ → K) (t : τ) : Alg_102 2 y (y t) := by
  have eva_108 : (X none - X (some t) : MvPolynomial (Option τ) ℤ) ≠ 0 :=
    sub_ne_zero.2 fun h => Option.some_ne_none t (X_injective h).symm
  have hb : Bounded_1 2 (X none - X (some t) : MvPolynomial (Option τ) ℤ) := (degree_coeff_bound_variable none).fg_adjoin_and_is_transcendence_basis (degree_coeff_bound_variable (some t))
  have ha : aeval (fun o : Option τ => o.elim (y t) y) (X none - X (some t) : MvPolynomial (Option τ) ℤ) = 0 := by
    rw [map_sub, aeval_X, aeval_X]
    exact sub_self _
  exact ⟨_, eva_108, hb, ha⟩

theorem map_polynomial_substitution {σ K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') (v : σ → K)
    (H : MvPolynomial σ ℤ) : f (aeval v H) = aeval (fun s => f (v s)) H := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left,
    RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ K')]
  rfl

theorem alg_108 {τ τ' K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {w : τ → K} {y : τ' → K'}
    (j : τ → τ') (hj : Function.Injective j) (hy : ∀ t, y (j t) = f (w t)) {g : ℕ} {x : K}
    (h : Alg_102 g w x) : Alg_102 g y (f x) := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := h
  have h1 : rename (Option.map j) H ≠ 0 := fun h0 =>
    h_ne_zero_173 (rename_injective _ (Option.map_injective hj) (h0.trans (map_zero _).symm))
  have e : ((fun o : Option τ' => o.elim (f x) y) ∘ Option.map j) = fun o => f (o.elim x w) := by
    funext o
    cases o
    · rfl
    · exact hy _
  have h2 : aeval (fun o : Option τ' => o.elim (f x) y) (rename (Option.map j) H) = 0 := by
    rw [aeval_rename, e, ← map_polynomial_substitution, h_loc_9833, map_zero]
  exact ⟨_, h1, h_loc_24104.rename _, h2⟩

theorem alg_of_size_of_bounded_root {τ k K : Type} [Field k] [CommRing K] [Algebra k K] (y : τ → K) {θ : k} {g : ℕ}
    {μ : MvPolynomial Unit ℤ} (hμ0 : μ ≠ 0) (h_loc_15469 : Bounded_1 g μ) (h_loc_16723 : aeval (fun _ => θ) μ = 0) :
    Alg_102 g y (algebraMap k K θ) := by
  have h1 : rename (fun _ : Unit => (none : Option τ)) μ ≠ 0 := fun h0 =>
    hμ0 (rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm))
  have h2 : aeval (fun o : Option τ => o.elim (algebraMap k K θ) y) (rename (fun _ : Unit => (none : Option τ)) μ) = 0 := by
    rw [aeval_rename]
    exact (map_polynomial_substitution (algebraMap k K) (fun _ => θ) μ).symm.trans (by rw [h_loc_16723, map_zero])
  exact ⟨_, h1, h_loc_15469.rename _, h2⟩

theorem aeval_specialise {σ k K : Type} [Field k] [CommRing K] [Algebra k K] (θ : k) (v : σ → K)
    (q : MvPolynomial (Option σ) ℤ) :
    aeval v (aeval (fun o : Option σ => o.elim (C θ) X) q) = aeval (fun o => o.elim (algebraMap k K θ) v) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem iterate_mono_of_prime_power_window (hG : Num_100 G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  polynomial_growth_condition_4.maj_100 hG g h

theorem twice_succ_le_prime_power_window (hG : Num_100 G) (c : ℕ) : 3 * c + 4 ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 c]

theorem period_series_relation (hG : Num_100 G) (g m : ℕ) (hm : m ≤ 2 * g + 1) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G^[3] g := by
  have hgg : g < G g := polynomial_growth_condition_4.lt_prime_power_window hG g
  have h_le_5658 : G g < G (G g) := polynomial_growth_condition_4.lt_prime_power_window hG _
  have h1 : 2 ^ (g + 1) + 1 ≤ G g := by
    have h2 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : (g + 2) ^ (g + 1) < (g + 2) ^ (g + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
    have := hG.2 g
    omega
  have h2 : (g + 1) ^ m ≤ G (G g) := by
    have h4 : 2 * g + 1 ≤ G g := by have := twice_succ_le_prime_power_window hG g; omega
    calc (g + 1) ^ m ≤ (2 * g + 3) ^ (2 * g + 3) :=
          (Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (2 * g + 1) := hG.2 _
      _ ≤ G (G g) := hG.1 h4
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ m) ≤ G g ^ G (G g) :=
        (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) h2)
    _ ≤ (G (G g) + 2) ^ (G (G g) + 2) :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G (G (G g)) := hG.2 _

open Classical in
def homogeneous_relations (S : SmoothHomogeneousPresentation) : Finset (MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :=
  Finset.univ.image fun p : Fin S.G.n × Fin (S.r + 1) => S.G.law p.1 p.2

open Classical in
theorem law_mem_presentation (S : SmoothHomogeneousPresentation) (j : Fin S.G.n) (l : Fin (S.r + 1)) : S.G.law j l ∈ homogeneous_relations S :=
  Finset.mem_image.2 ⟨(j, l), Finset.mem_univ _, rfl⟩

theorem card_polynomial_family_le_1 (hG : Num_100 G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} (hL : S.G.addition_law_bound_1 g θ)
    (hr : S.r + 1 ≤ g) : (homogeneous_relations S).card ≤ G^[3] g := by
  classical
  obtain ⟨s, hs, hcard⟩ := exists_finset_bounded_polynomials_1 (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) g
  have hsub : homogeneous_relations S ⊆ s.image fun q => aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    exact Finset.mem_image.2 ⟨q, hs q hq, e⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hcard.trans (period_series_relation hG g _ ?_)))
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

theorem apply_iterate_eq_succ (n g : ℕ) : G (G^[n] g) = G^[n + 1] g := (Function.iterate_succ_apply' G n g).symm

theorem projective_coordinate_size_bound_1 (h_loc_23921 : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k} (hL : S.G.addition_law_bound_1 g θ)
    (hr : S.r + 1 ≤ g) (E : FinitelyIndexedField) [Algebra S.k E.K] (hτ : Fintype.card E.τ ≤ G g) {X₀ Y₀ : Fin (S.r + 1) → E.K}
    (hθ : Alg_102 g E.y (algebraMap S.k E.K θ)) (hX : ∀ l, Alg_102 (G^[4] g) E.y (X₀ l))
    (hY : ∀ l, Alg_102 (G^[4] g) E.y (Y₀ l)) (b b' : Fin (S.r + 1)) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ homogeneous_relations S) :
    E.Inv_100 (G^[8] g) (exists_finite_bihomogeneous_relations S θ (homogeneous_relations S) X₀ Y₀ b b' (aeval (Sum.elim X₀ Y₀) d₀)) ∧
      Alg_102 (G^[8] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
  classical
  have hA := h_loc_23921.alg_size_arithmetic
  have h_le_7478 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => iterate_mono_of_prime_power_window hG g h
  have h_le_4488 : g ≤ G^[4] g := le_trans (by omega) (polynomial_growth_condition_4.add_le_iterate_succ_of_le_iterate_2 hG g 4)
  have h_loc_11455 : ∀ d ∈ homogeneous_relations S, Alg_102 (G^[5] g) E.y (aeval (Sum.elim X₀ Y₀) d) := by
    intro d hd
    obtain ⟨⟨j, l⟩, -, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨q, hq, e⟩ := hL j l
    rw [← e, aeval_specialise]
    have hw : ∀ o, Alg_102 (G^[4] g) E.y
        ((fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) o) := by
      rintro (_ | (l | l))
      · exact hθ.mono h_le_4488
      · exact hX l
      · exact hY l
    have := (h_loc_23921.exists_bounded_rational_representation E (G^[4] g) (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)))).1 _
      (aeval (fun o => o.elim (algebraMap S.k E.K θ) (Sum.elim X₀ Y₀)) q) hw
      ⟨q, 1, hq.mono h_le_4488, bounded_of_variable_or_constant _, by simp, by simp⟩
    rwa [apply_iterate_eq_succ (G := G)] at this
  have hinv : Alg_102 (G^[6] g) E.y (aeval (Sum.elim X₀ Y₀) d₀)⁻¹ := by
    have := Pol_100.integral_subfield_condition_1.exi_104 hA (h_loc_11455 d₀ hd₀)
    rwa [apply_iterate_eq_succ (G := G)] at this
  have hcard : (homogeneous_relations S).card ≤ G^[3] g := card_polynomial_family_le_1 hG S hL hr
  have neg_three_quarters_lt_im : 3 * G^[3] g + 4 ≤ G^[4] g := by
    have := twice_succ_le_prime_power_window hG (G^[3] g)
    rwa [apply_iterate_eq_succ (G := G)] at this
  have hg3 : g ≤ G^[3] g := le_trans (by omega) (polynomial_growth_condition_4.add_le_iterate_succ_of_le_iterate_2 hG g 3)
  refine ⟨⟨hτ.trans (h_le_7478 (i := 1) (by omega)), ?_, ?_⟩, hinv.mono (h_le_7478 (by omega))⟩
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe]
    have := h_le_7478 (i := 4) (j := 8) (by omega)
    omega
  · rintro (_ | _ | l | (_ | _) | d)
    · exact (h_loc_11455 d₀ hd₀).mono (h_le_7478 (by omega))
    · exact hθ.mono (h_le_4488.trans (h_le_7478 (by omega)))
    · rcases l with l | l
      · exact (hX l).mono (h_le_7478 (by omega))
      · exact (hY l).mono (h_le_7478 (by omega))
    · have := Pol_100.integral_subfield_condition_1.exi_104 hA (hY b')
      rw [apply_iterate_eq_succ (G := G)] at this
      exact this.mono (h_le_7478 (by omega))
    · have := Pol_100.integral_subfield_condition_1.exi_104 hA (hX b)
      rw [apply_iterate_eq_succ (G := G)] at this
      exact this.mono (h_le_7478 (by omega))
    · have := (hA E (G^[6] g) _ _ ((h_loc_11455 d.1 d.2).mono (h_le_7478 (by omega))) hinv).2.1
      rw [apply_iterate_eq_succ (G := G)] at this
      simp only [exists_finite_bihomogeneous_relations, div_eq_mul_inv]
      exact this.mono (h_le_7478 (by omega))

end number_field_finite_place_condition
end Corollaries_1.LogCotangent_1
