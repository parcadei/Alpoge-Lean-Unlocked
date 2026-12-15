module
public import P.FiniteRingCriterion_M71145
public import P.MatrixDiffNeZero_M78638
public import P.HomogeneousVanishingPoint_M60411
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial curve_open_pair_data

namespace curve_open_pair_data.GradedFreeComplex

variable {ι B : Type} [CommRing B] (C : GradedFreeComplex ι B)

structure IdealResolutionAugmentation (𝔞 : Ideal (MvPolynomial ι B)) : Prop where
  rank_zero : C.rank 0 = 1
  twist_zero_eq_zero : ∀ k, C.twist 0 k = 0
  degree_zero_vector_condition : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
    (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞

def bidegree_condition (r t : ℕ) : Prop := ∀ j ≤ r, ∀ l, C.twist j l ≤ t

end curve_open_pair_data.GradedFreeComplex

namespace ExplicitInequalities_1

def weierstrass_degree_bound (t r : ℕ) : ℕ := t + 1 - r

def uniform_threshold_condition (n₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (B ι : Type) [CommRing B] [Fintype ι] [LinearOrder ι] (C : GradedFreeComplex ι B)
    (𝔞 : Ideal (MvPolynomial ι B)) (t : ℕ) (d₀ : ℤ), C.IdealResolutionAugmentation 𝔞 →
    (∀ j, j + 2 ≤ Fintype.card ι → C.signed_degree_admissible j d₀) → C.bidegree_condition (Fintype.card ι) t →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ t (Fintype.card ι) ≤ m →
      witt_growth_condition (tensor_mul_var 𝔞 (ν →₀ B')) (tensor_degree_filtration 𝔞 (ν →₀ B')) q m

theorem primrec_resolution_bound : Primrec₂ weierstrass_degree_bound :=
  Primrec.nat_sub.comp (Primrec.succ.comp Primrec.fst) Primrec.snd

theorem computable_polynomial_operation : Computable₂ weierstrass_degree_bound := primrec_resolution_bound.to_comp

theorem uniform_threshold_condition.mono {n₀ n₁ : ℕ → ℕ → ℕ} (h : uniform_threshold_condition n₀)
    (hn : ∀ t r, n₀ t r ≤ n₁ t r) : uniform_threshold_condition n₁ :=
  fun B ι _ _ _ C 𝔞 t d₀ hC hex hlo_166 hloc B' ν _ _ q m hm =>
    h B ι C 𝔞 t d₀ hC hex hlo_166 hloc B' ν q m ((hn _ _).trans hm)

section

variable {B ι : Type} [CommRing B] {C : GradedFreeComplex ι B}

theorem exists_graded_complex_bound (C : GradedFreeComplex ι B) (r : ℕ) : ∃ t, C.bidegree_condition r t := by
  refine ⟨(Finset.range (r + 1)).sup fun j => Finset.univ.sup fun l => (C.twist j l).toNat,
    fun j hj l => (Int.self_le_toNat _).trans (Int.ofNat_le.mpr ?_)⟩
  exact (Finset.le_sup (f := fun l => (C.twist j l).toNat) (Finset.mem_univ l)).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup fun l => (C.twist j l).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem signed_degree_admissible_of_exact {j : ℕ}
    (h : ∀ v, (C.diff j).mulVec v = 0 → ∃ u, (C.diff (j + 1)).mulVec u = v) (d₀ : ℤ) :
    C.signed_degree_admissible j d₀ :=
  fun _ _ v _ wed_100 => h v wed_100

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] {𝔞 : Ideal (MvPolynomial ι B)} {t : ℕ} {d₀ : ℤ}

theorem finite_index_range_bound (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.signed_degree_admissible j d₀)
    (hlo_166 : C.bidegree_condition (Fintype.card ι) t) {m : ℤ} (hm : t < m + Fintype.card ι) (n : ℕ) :
    C.integer_degree_condition 0 n m := by
  rcases le_or_gt n (Fintype.card ι) with hn | hn
  · exact finite_ring_criterion_3 ι B C n m d₀ hn (fun j hj => hex j (by omega))
      fun l => (hlo_166 _ (Nat.sub_le _ _) l).trans_lt hm
  · exact complex_condition_above_card C n m hn

theorem localized_resolution_degree_bound (hC : C.IdealResolutionAugmentation 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.signed_degree_admissible j d₀)
    (hlo_166 : C.bidegree_condition (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) {m : ℤ}
    (hm : t < m + Fintype.card ι) : Module.Flat B (C.eventually_filtration_succ_eq m) :=
  graded_polynomial_property_2 group_ring_condition_holds ι B C m
    (fun n _ => finite_index_range_bound hex hlo_166 hm n)
    fun J blo_104 => laurent_polynomial_result ι B C 𝔞 hC.twist_zero_eq_zero hC.degree_zero_vector_condition hloc J blo_104 m

theorem resolution_base_change (hC : C.IdealResolutionAugmentation 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.signed_degree_admissible j d₀)
    (hlo_166 : C.bidegree_condition (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c))))
    {R : Type} [CommRing R] (φ : B →+* R) (q : ℕ) {m : ℕ}
    (hm : weierstrass_degree_bound t (Fintype.card ι) ≤ m) : valuation_level_condition.quotient_homogeneous_piece_growth (𝔞.map (map φ)) q m := by
  let _ := φ.toAlgebra
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι →
      (C.stable_under_base_changed_endomorphism φ).signed_degree_admissible j (max d₀ (t + 1 - Fintype.card ι)) := fun j hj =>
    finite_ring_property_1 ι B R C _ (Fintype.card ι - 1)
      (fun i hi d hd => hex i (by omega) d ((le_max_left _ _).trans hd))
      (fun d hd => localized_resolution_degree_bound hC hex hlo_166 hloc
        (by have := (le_max_right _ _).trans hd; omega)) j (by omega)
  exact homogeneous_polynomial_principle ι R (C.stable_under_base_changed_endomorphism φ) (𝔞.map (map φ)) hC.rank_zero
    hC.twist_zero_eq_zero (polynomial_tensor_map_condition_holds ι B R φ C 𝔞 hC.degree_zero_vector_condition) q m
    (finite_index_range_bound hex' hlo_166 (by unfold weierstrass_degree_bound at hm; omega) q)

end

theorem resolution_bound_spec : uniform_threshold_condition weierstrass_degree_bound := by
  intro B ι _ _ _ C 𝔞 t d₀ hC hex hlo_166 hloc B' ν _ _ q m hm
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine homogeneous_vanishing ι B B' ν 𝔞 q m ?_
    rw [Fintype.card_eq_zero, weierstrass_degree_bound] at hm
    omega
  exact polynomial_structure_theorem ι B B' ν 𝔞 q m
    (resolution_base_change hC hex hlo_166 hloc (algebraMap B B') q hm)

theorem successor_polynomial_condition : uniform_threshold_condition fun t _ => t + 1 :=
  resolution_bound_spec.mono fun _ _ => Nat.sub_le _ _

theorem coordinate_complex_augmentation (B : Type) [CommRing B] :
    (univariate_free_complex B).IdealResolutionAugmentation (Ideal.span {X 0}) ∧
      (univariate_free_complex B).bidegree_condition 1 1 := by
  refine ⟨⟨rfl, fun _ => rfl, ?_⟩, fun j hj _ => Int.ofNat_le.mpr hj⟩
  change ∀ v : Fin 1 → MvPolynomial (Fin 1) B,
    (∃ u : Fin 1 → _, (Matrix.of fun _ _ : Fin 1 => X 0).mulVec u = v) ↔ ∀ k, v k ∈ _
  intro v
  simp only [funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Ideal.mem_span_singleton]
  exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu.symm⟩, fun ⟨a, ha⟩ => ⟨fun _ => a, ha.symm⟩⟩

end ExplicitInequalities_1

end w_arith.AbelianHeights_1
