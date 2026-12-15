module

public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

variable {σ : Type}

private theorem bounded_of_lift {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem sum_nat_abs_coeff_eq_sum_support {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem coeff_norm_sub_le_1 (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← sum_nat_abs_coeff_eq_sum_support (support_sub σ P Q),
    ← sum_nat_abs_coeff_eq_sum_support (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← sum_nat_abs_coeff_eq_sum_support (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem coeff_norm_sum_rename {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem bounded_x_none_sub_rename {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) :
    Bounded_1 (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (coeff_norm_sub_le_1 _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [coeff_norm_sum_rename (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem x_none_sub_rename_ne_zero (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private def integer_polynomial_to_fraction_field (σ : Type) :
    MvPolynomial σ ℤ →+* FractionRing (MvPolynomial σ ℚ) :=
  (algebraMap (MvPolynomial σ ℚ) _).comp (map (Int.castRingHom ℚ))

private theorem polynomial_encoding_injective : Function.Injective (integer_polynomial_to_fraction_field σ) :=
  (IsFractionRing.injective (MvPolynomial σ ℚ) _).comp
    (map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem aev_103 {ι A B : Type} [CommRing A] [CommRing B] {_ : Algebra ℤ A}
    {_ : Algebra ℤ B} (φ : A →+* B) (w : ι → A) (H : MvPolynomial ι ℤ) :
    aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def finite_index_field (σ : Type) [Fintype σ] : FinitelyIndexedField where
  K := FractionRing (MvPolynomial σ ℚ)
  τ := σ
  y i := integer_polynomial_to_fraction_field σ (X i)
  indep := by
    let e : MvPolynomial σ ℚ →ₐ[ℚ] FractionRing (MvPolynomial σ ℚ) :=
      { algebraMap (MvPolynomial σ ℚ) _ with
        commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
          ((algebraMap (MvPolynomial σ ℚ) _).comp (algebraMap ℚ _)) (algebraMap ℚ _)) r }
    have hinj : Function.Injective e := IsFractionRing.injective (MvPolynomial σ ℚ) _
    convert (algebraicIndependent_X σ ℚ).map' hinj
    simp only [integer_polynomial_to_fraction_field, RingHom.comp_apply, map_X]
    rfl

private theorem alg_of_size_normalized_eval {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : Bounded_1 g P) : Alg_102 (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, x_none_sub_rename_ne_zero P, bounded_x_none_sub_rename hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ (b + 2) := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
    _ ≤ G b := hG.2 b

theorem interfield_integral_criterion : intermediate_field_lifting_condition := by
  intro G G' hGG' h_loc_10044 g ι _ f hcard hf
  have hz : (finite_index_field ι).Inv_100 (g + 1) fun o => integer_polynomial_to_fraction_field ι (f o) := by
    refine ⟨hcard.trans (Nat.le_succ g), by simpa using hcard, fun o => ?_⟩
    have h : aeval (finite_index_field ι).y (f o) = integer_polynomial_to_fraction_field ι (f o) :=
      (aev_103 (integer_polynomial_to_fraction_field ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))
    change Alg_102 (g + 1) _ (integer_polynomial_to_fraction_field ι (f o))
    exact h ▸ alg_of_size_normalized_eval (finite_index_field ι).y (hf o)
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h_loc_10044 _ (g + 1) _ _ hz
    ((Fintype.card_congr' rfl : Fintype.card (finite_index_field ι).τ = Fintype.card ι).trans_lt
      (by simp))
  refine ⟨H, h_ne_zero_173, bounded_of_lift ?_ h_loc_24104, polynomial_encoding_injective ?_⟩
  · have hG := hGG'.1
    calc G (g + 1) ≤ G^[2] g := hG.1 ((Nat.lt_succ_self _).trans_le
        ((Nat.le_self_pow (by omega) _).trans (hG.2 g))).le
      _ ≤ G^[99] g := Function.monotone_iterate_of_id_le (prime_power_window_bounds_1 hG) (by norm_num) g
      _ ≤ G' g := hGG'.2 g
  · rw [map_zero]
    exact (aev_103 _ f H).symm.trans hH

end Pol_100
end w_arith.V.EffectiveForm_1
