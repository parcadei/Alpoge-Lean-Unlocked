module
public import P.UltrafilterBoxFamily_M11172
public import P.ResidueCongrMul_M19170
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.height_bound_of_growth_duality
open NumberField MvPolynomial w_arith.V.EffectiveForm_1 GeneratedCotangent_1

theorem aeval_specialise {k R : Type} [CommRing k] [CommRing R] [Algebra k R] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) (u : Fin (r + 1) → R) :
    aeval u (specialise_1 θ p) = aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k R θ) u) p := by
  induction p using MvPolynomial.induction_on with
  | C m => simp [specialise_1]
  | add p p' hp hp' => simp only [specialise_1, map_add] at hp hp' ⊢; rw [hp, hp']
  | mul_X p v hp =>
    simp only [specialise_1, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem aeval_mem_and_residue {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F) {n : Type} (u : n → K)
    (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial n ℤ) :
    aeval u p ∈ z.A ∧ z.val (aeval u p) = aeval (fun l => z.val (u l)) p := by
  induction p using MvPolynomial.induction_on with
  | C m =>
    have hm : ((m : ℤ) : K) ∈ z.A := intCast_mem z.A m
    have e1 : aeval u (C m : MvPolynomial n ℤ) = (m : K) := by simp
    have e2 : aeval (fun l => z.val (u l)) (C m : MvPolynomial n ℤ) = (m : F) := by simp
    rw [e1, e2]
    refine ⟨hm, ?_⟩
    simp only [w_arith.V.FieldValuedPoint.val, dif_pos hm]
    have : (⟨(m : K), hm⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  | add p p' hp hp' =>
    refine ⟨by rw [map_add]; exact z.A.add_mem hp.1 hp'.1, ?_⟩
    rw [map_add, map_add, generating_point_field_extension_condition.has_value_at_add z hp.1 hp'.1, hp.2, hp'.2]
  | mul_X p l hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact z.A.mul_mem hp.1 (hu l), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, generating_point_field_extension_condition.residue_congr_mul z hp.1 (hu l), hp.2]

theorem generates_of_adjoin_eq_top {k K : Type} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K] {θ : k}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {r : ℕ} {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) :
    gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) = ⊤ := by
  set S := gen (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) with hS
  have h_mem_1539 : algebraMap k K θ ∈ S := IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
  have h_loc_3362 : ∀ l, ξ l ∈ S := fun l => IntermediateField.subset_adjoin ℚ _ ⟨some l, rfl⟩
  have hk : ∀ c : k, algebraMap k K c ∈ S := by
    intro c
    have hc : c ∈ IntermediateField.adjoin ℚ {θ} := by rw [hθ]; exact IntermediateField.mem_top
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h_mem_1539
    | algebraMap x =>
      rw [← IsScalarTower.algebraMap_apply]
      exact S.algebraMap_mem x
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact S.mul_mem hx hy
    | inv x _ hx => rw [map_inv₀]; exact S.inv_mem hx
  let polynomial_base : IntermediateField k K :=
    { S.toSubfield with algebraMap_mem' := hk }
  have hle : IntermediateField.adjoin k (Set.range ξ) ≤ polynomial_base :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact h_loc_3362 l)
  rw [hξ] at hle
  refine eq_top_iff.2 fun x _ => ?_
  exact hle (IntermediateField.mem_top : x ∈ (⊤ : IntermediateField k K))

variable {k : Type} [Field k] {r : ℕ} {h_arg_4678 : Type} {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k}

theorem cone_condition_of_prime_windows [CharZero k] {G : ℕ → ℕ} (h_arg_1447 : specialization_point_lifting G) {θ : k} (hθ : IntermediateField.adjoin ℚ {θ} = ⊤)
    {K : Type} [Field K] [CharZero K] [Algebra k K] {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) {τ : Type} [Fintype τ] (y : τ → K)
    (hy : AlgebraicIndependent ℚ y) (n : ℕ) (hcard : Fintype.card τ ≤ n) (hr : r + 2 ≤ n)
    (h_lt_798 : Alg_102 n y (algebraMap k K θ)) (h_loc_6851 : ∀ l, Alg_102 n y (ξ l)) :
    ∃ h : MvPolynomial (Option (Fin (r + 1))) ℤ, Bounded_1 (G n) h ∧
      aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) ξ) h ≠ 0 ∧
      ∀ (F : Type) [Field F] [Algebra k F] (x : Fin (r + 1) → F),
        (∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0) →
        aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 →
        ∃ block_witt_lift : w_arith.V.FieldValuedPoint K F, point_preserves_bounded_nonvanishing n y block_witt_lift ∧ block_witt_lift.val (algebraMap k K θ) = algebraMap k F θ ∧
          ∀ l, block_witt_lift.val (ξ l) = x l := by
  classical
  let E : FinitelyIndexedField := ⟨K, τ, y, hy⟩
  let w : Option (Fin (r + 1)) → K := fun v => v.elim (algebraMap k K θ) ξ
  have map_product_le_add_degree_1 : E.Inv_100 n w := by
    refine ⟨hcard, by simp [hr], fun v => ?_⟩
    cases v with
    | none => exact h_lt_798
    | some l => exact h_loc_6851 l
  obtain ⟨h, hh, hw0, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_arg_1447 E n (Option (Fin (r + 1))) w map_product_le_add_degree_1 (generates_of_adjoin_eq_top hθ hξ)
  refine ⟨h, hh, hw0, fun F _ _ x hspec hx => ?_⟩
  have commuting_matrix_polynomial_relation : Specialises_1 w (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) := by
    intro f hf
    rw [← aeval_specialise] at hf ⊢
    exact hspec _ hf
  obtain ⟨block_witt_lift, hD, wed_100⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F _ commuting_matrix_polynomial_relation hx
  exact ⟨block_witt_lift, hD, wed_100 none, fun l => wed_100 (some l)⟩

section sizes
open MvPolynomial

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded_1 g P) : Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P 0).1 hg hP

theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 i

theorem alg_111 {τ R : Type} [CommRing R] {y : τ → R} {x : R} {g g' : ℕ} (hg : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono hg hb, he⟩

theorem sized_unit_family {k : Type} [Field k] {r : ℕ} {g : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k}
    (hp : Sized_1 g θ p) : mv_polynomial_parameter_condition g (fun _ : Unit => θ) p := by
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨rename (fun v : Option (Fin (r + 1)) => v.elim (Sum.inl ()) Sum.inr) q,
    (bombieri_lang_height_conjecture_holds_1 _ _ g g q 0).2.2.2.2.2.2.2.2.2.1 hq _, ?_⟩
  rw [aeval_rename]
  unfold specialise_1
  exact congrArg (fun f => aeval f q) (funext fun v => by cases v <;> rfl)

theorem polynomial_condition_mono_3 {γ k : Type} [Field k] {r : ℕ} {g g' : ℕ} {c : γ → k} {p : MvPolynomial (Fin (r + 1)) k}
    (hg : g ≤ g') (hp : mv_polynomial_parameter_condition g c p) : mv_polynomial_parameter_condition g' c p := by
  obtain ⟨q, hq, he⟩ := hp
  exact ⟨q, effective_form_bound_mono hg hq, he⟩

theorem marked_coordinate_relation {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GeneratingPointData o ξ} {g g' : ℕ} {c : γ → k} {U : Finset γ}
    {T : Finset (Fin (r + 1))} (hΦ : Φ.homogeneous_chart_data g c U T) (hg : g ≤ g') : Φ.homogeneous_chart_data g' c U T := by
  obtain ⟨h1, h2, h3, h4, h5, abv_100, h7⟩ := hΦ
  refine ⟨h1, h2.trans hg, fun a b l => ?_, h4, h5, fun j => alg_111 hg (abv_100 j), fun l =>
    ⟨alg_111 hg (h7 l).1, fun i => alg_111 hg ((h7 l).2 i)⟩⟩
  obtain ⟨q, hq, he⟩ := h3 a b l
  exact ⟨q, effective_form_bound_mono hg hq, he⟩

theorem effective_coset_condition_mono {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type} [Fintype ι]
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {g g' : ℕ} {θ : k} (h : effective_coset_condition_1 g θ ρ ω)
    (hg : g ≤ g') : effective_coset_condition_1 g' θ ρ ω := by
  obtain ⟨h1, ⟨μ, hμ, h_loc_15469, h_arg_11062⟩, h3, h4, h5, abv_100, h7, h_loc_9582⟩ := h
  refine ⟨h1, ⟨μ, hμ, effective_form_bound_mono hg h_loc_15469, h_arg_11062⟩, h3.trans hg, h4.trans hg, h5.trans hg, abv_100.trans hg,
    fun i => ?_, fun a b l => ?_⟩
  · obtain ⟨q, hq, he⟩ := h7 i
    exact ⟨q, effective_form_bound_mono hg hq, he⟩
  · obtain ⟨q, hq, he⟩ := h_loc_9582 a b l
    exact ⟨q, effective_form_bound_mono hg hq, he⟩

theorem alg_of_size_of_bounded_relation {k K τ : Type} [Field k] [Field K] [Algebra k K] {θ : k} {g : ℕ}
    (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Bounded_1 g μ ∧ aeval (fun _ => θ) μ = 0) (y : τ → K) :
    Alg_102 g y (algebraMap k K θ) := by
  obtain ⟨μ, hμ, hb, he⟩ := hμ
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, ?_, (bombieri_lang_height_conjecture_holds_1 _ _ g g μ 0).2.2.2.2.2.2.2.2.2.1 hb _, ?_⟩
  · exact fun h0 => hμ (rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h0, map_zero]))
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap k K θ) y) ∘ fun _ : Unit => (none : Option τ)) =
        fun _ => algebraMap k K θ := rfl
    rw [this]
    have h2 := congrArg (algebraMap k K) he
    rw [map_zero, ← aeval_algebraMap_apply] at h2
    exact h2

theorem specialize_base_scalar {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F]
    (z : w_arith.V.FieldValuedPoint K F) {θ : k} (hθ : algebraMap k K θ ∈ z.A) (h_loc_5400 : z.val (algebraMap k K θ) = algebraMap k F θ)
    {r : ℕ} (u : Fin (r + 1) → K) (hu : ∀ l, u l ∈ z.A) (p : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval u (specialise_1 θ p) ∈ z.A ∧ z.val (aeval u (specialise_1 θ p)) = aeval (fun l => z.val (u l)) (specialise_1 θ p) := by
  rw [aeval_specialise, aeval_specialise]
  obtain ⟨h1, h2⟩ := aeval_mem_and_residue z (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k K θ) u)
    (fun v => by cases v with | none => exact hθ | some l => exact hu l) p
  refine ⟨h1, ?_⟩
  rw [h2]
  refine congrArg (fun f => aeval f p) (funext fun v => ?_)
  cases v with
  | none => exact h_loc_5400
  | some l => rfl

theorem total_degree_specialization_le {k : Type} [Field k] {r : ℕ} (θ : k)
    (p : MvPolynomial (Option (Fin (r + 1))) ℤ) : (specialise_1 θ p).totalDegree ≤ p.totalDegree := by
  classical
  unfold specialise_1
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun i => d i) fun i _ => (totalDegree_pow _ _).trans ?_) (le_totalDegree hd)
  have h1 : (Option.elim i (C θ) X : MvPolynomial (Fin (r + 1)) k).totalDegree ≤ 1 := by
    cases i with
    | none => simp
    | some l => exact (totalDegree_X l).le
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ h1
    _ = d i := mul_one _

end sizes

end Corollaries_1.LogCotangent_1.height_bound_of_growth_duality
