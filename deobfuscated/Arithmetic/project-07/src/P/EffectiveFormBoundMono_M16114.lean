module
public import P.InvariantSiegelFamily_M34407

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100
open MvPolynomial

private theorem coeff_mass_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ (P + Q).support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by
          have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
          rw [h]; exact Int.natAbs_add_le _ _
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum_of_subset support_add
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib]
        congr 1
        · symm
          refine Finset.sum_subset Finset.subset_union_left fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]
        · symm
          refine Finset.sum_subset Finset.subset_union_right fun a _ ha => ?_
          rw [notMem_support_iff] at ha
          simp [ha]

private theorem bounded_x_none_sub_rename {ι : Type} {g : ℕ} {p : MvPolynomial ι ℤ} (hp : Bounded_1 g p) :
    Bounded_1 (g + 1) (X none - rename some p : MvPolynomial (Option ι) ℤ) := by
  classical
  refine ⟨?_, ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; omega
    · exact (totalDegree_rename_le _ _).trans (hp.1.trans (Nat.le_succ g))
  · rw [sub_eq_add_neg]
    refine (coeff_mass_add_le _ _).trans ?_
    have hX : ∑ a ∈ (X none : MvPolynomial (Option ι) ℤ).support,
        ((X none : MvPolynomial (Option ι) ℤ).coeff a).natAbs = 1 := by
      rw [support_X]; simp
    have hr : ∑ a ∈ (-rename some p).support, ((-rename some p).coeff a).natAbs =
        ∑ a ∈ p.support, (p.coeff a).natAbs := by
      rw [support_neg, support_rename_of_injective (Option.some_injective ι),
        Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective (Option.some_injective ι) h]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MvPolynomial.coeff_neg, Int.natAbs_neg, coeff_rename_mapDomain _ (Option.some_injective ι)]
    rw [hX, hr, pow_succ]
    have := hp.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : Num_100 G) (g : ℕ) : G (g + 1) ≤ G^[99] g := by
  have local_valuation_transfer_of_variable_family : ∀ b, b + 1 ≤ G b := fun b =>
    (Nat.le_succ _).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))
  have hmono : Monotone fun m => G^[m] g :=
    fun m n h => Function.monotone_iterate_of_id_le (fun b => (Nat.le_succ b).trans (local_valuation_transfer_of_variable_family b)) h g
  calc G (g + 1) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hG.1 (local_valuation_transfer_of_variable_family g)
    _ ≤ G^[99] g := hmono (by norm_num)

private def cyclotomic_coordinate_field_1 (ι : Type) : Type := FractionRing (MvPolynomial ι ℚ)

private instance (ι : Type) : Field (cyclotomic_coordinate_field_1 ι) := inferInstanceAs (Field (FractionRing (MvPolynomial ι ℚ)))

private def rational_polynomial_embedding (ι : Type) : MvPolynomial ι ℚ →+* cyclotomic_coordinate_field_1 ι :=
  algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private theorem rational_polynomial_embedding_injective (ι : Type) : Function.Injective (rational_polynomial_embedding ι) :=
  IsFractionRing.injective (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))

private instance (ι : Type) : CharZero (cyclotomic_coordinate_field_1 ι) := charZero_of_injective_ringHom (rational_polynomial_embedding_injective ι)

private def right_tensor_fraction_embedding (ι : Type) : MvPolynomial ι ℤ →+* cyclotomic_coordinate_field_1 ι :=
  (rational_polynomial_embedding ι).comp (MvPolynomial.map (Int.castRingHom ℚ))

private theorem right_tensor_fraction_embedding_injective (ι : Type) : Function.Injective (right_tensor_fraction_embedding ι) :=
  (rational_polynomial_embedding_injective ι).comp (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem aeval_int_comp_ring_hom {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (v : σ → A)
    (P : MvPolynomial σ ℤ) : aeval (φ ∘ v) P = φ (aeval v P) :=
  (comp_aeval_apply v φ.toIntAlgHom P).symm

private abbrev finite_indexed_field (ι : Type) [Fintype ι] : FinitelyIndexedField where
  K := cyclotomic_coordinate_field_1 ι
  τ := ι
  y := right_tensor_fraction_embedding ι ∘ X
  indep := by
    have := (algebraicIndependent_X ι ℚ).map' (f := (rational_polynomial_embedding ι).toRatAlgHom) (rational_polynomial_embedding_injective ι)
    convert this using 1
    funext i
    simp [right_tensor_fraction_embedding]

private theorem x_none_sub_rename_ne_zero {ι : Type} (p : MvPolynomial ι ℤ) :
    (X none - rename some p : MvPolynomial (Option ι) ℤ) ≠ 0 := by
  classical
  intro h0
  have h1 : (X none : MvPolynomial (Option ι) ℤ) = rename some p := sub_eq_zero.mp h0
  have h2 : none ∈ (rename some p).vars := by rw [← h1, vars_X]; exact Finset.mem_singleton_self _
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ _ h2)
  exact Option.some_ne_none i hi

theorem interfield_integral_criterion : intermediate_field_lifting_condition := by
  intro G G' hL hC g ι _ f hι hf
  classical
  have extended_function_family : (finite_indexed_field ι).Inv_100 (g + 1) (fun o => right_tensor_fraction_embedding ι (f o)) := by
    refine ⟨hι.trans (Nat.le_succ g), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]; omega
    · refine ⟨X none - rename some (f o), x_none_sub_rename_ne_zero _, bounded_x_none_sub_rename (hf o), ?_⟩
      change aeval (fun o' : Option ι => o'.elim (right_tensor_fraction_embedding ι (f o)) (right_tensor_fraction_embedding ι ∘ X))
        (X none - rename some (f o)) = 0
      rw [map_sub, aeval_X, aeval_rename, sub_eq_zero]
      exact ((aeval_int_comp_ring_hom (right_tensor_fraction_embedding ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))).symm
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := hC (finite_indexed_field ι) (g + 1) (Option ι) _ extended_function_family (by
    change Fintype.card ι < Fintype.card (Option ι)
    rw [Fintype.card_option]; omega)
  refine ⟨H, h_ne_zero_173, effective_form_bound_mono h_loc_24104 ((le_iterate_of_prime_power_window_3 hL.1 g).trans (hL.2 g)), ?_⟩
  apply right_tensor_fraction_embedding_injective ι
  rw [map_zero]
  exact (aeval_int_comp_ring_hom (right_tensor_fraction_embedding ι) f H).symm.trans h_loc_9833

end w_arith.V.EffectiveForm_1.Pol_100
