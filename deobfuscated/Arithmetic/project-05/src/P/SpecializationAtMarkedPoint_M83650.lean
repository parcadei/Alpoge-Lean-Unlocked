module
public import P.ExistsIndependentSubfamilySpanEq_M24853
public import P.Value_M42907
public import P.SpecializationComparison_M44924
public import P.AlgOfSizeMono_M72554
public import P.LogHeightLeSumLogHeight_M61191

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_lift.Fra_100
open NumberField Height Module MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 number_field_valuation_condition_17

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {Y : Type} [Fintype Y] {n : ℕ}

abbrev sta_100 (γ : Type) (r : ℕ) (Y : Type) (n : ℕ) : Type := (γ ⊕ Fin (r + 1)) ⊕ (Y × Fin n)

def specialization_at_marked_point (c : γ → k) (ξ : Fin (r + 1) → K) (y : Y → Fin n → K) : sta_100 γ r Y n → K :=
  Sum.elim (Sum.elim (fun j => algebraMap k K (c j)) ξ) fun p => y p.1 p.2

def exists_embedding_transcendental_image (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : Finset (sta_100 γ r Y n) :=
  (U.disjSum T).map ⟨Sum.inl, Sum.inl_injective⟩

def sum_complement_equiv (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : U ⊕ T ≃ exists_embedding_transcendental_image U T Y n :=
  Equiv.ofBijective (fun a => ⟨.inl (Sum.map Subtype.val Subtype.val a), by cases a <;> simp [exists_embedding_transcendental_image]⟩) (by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;>
        first | exact absurd h' id | (congr 1; exact Subtype.ext h')
    · rintro ⟨x, hx⟩
      simp only [exists_embedding_transcendental_image, Finset.mem_map, Finset.mem_disjSum, Function.Embedding.coeFn_mk] at hx
      obtain ⟨x, (⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩), rfl⟩ := hx
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
      · exact ⟨.inr ⟨t, ht⟩, rfl⟩)

variable {c : γ → k} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem combine_coordinates_reindex_1 (y : Y → Fin n → K) (a : U ⊕ T) :
    specialization_at_marked_point c ξ y (sum_complement_equiv U T Y n a) = combine_selected_coordinates c U ξ T a := by
  cases a <;> rfl

theorem combine_coordinates_reindex (y : Y → Fin n → K) :
    (fun t : exists_embedding_transcendental_image U T Y n => specialization_at_marked_point c ξ y t) = combine_selected_coordinates c U ξ T ∘ (sum_complement_equiv U T Y n).symm := by
  funext t
  obtain ⟨a, rfl⟩ := (sum_complement_equiv U T Y n).surjective t
  simp [combine_coordinates_reindex_1]

private theorem bounded_rename_of_le {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem alg_of_size_comp_equiv {g : ℕ} {τ τ' R : Type} [CommRing R] {v : τ → R} (e : τ' ≃ τ) {x : R}
    (h : Alg_102 g v x) : Alg_102 g (v ∘ e) x := by
  obtain ⟨H, h0, hb, he⟩ := h
  have hf : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    bounded_rename_of_le hf hb, ?_⟩
  have hc : (fun o : Option τ' => o.elim x (v ∘ e)) ∘ Option.map e.symm = fun o => o.elim x v := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc, he]

theorem algebraic_of_bounded_size {τ : Type} {v : τ → K} (wed_100 : AlgebraicIndependent ℚ v) {e : ℕ} {x : K}
    (hx : Alg_102 e v x) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  obtain ⟨cont_diff_and_polynomial_of_linear_generators, hp0, hpx⟩ := Pol_100.PolynomialDescent_2.is_algebraic_adjoin_of_alg_of_size wed_100 hx
  let f : Algebra.adjoin ℚ (Set.range v) →+* IntermediateField.adjoin ℚ (Set.range v) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range v))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨cont_diff_and_polynomial_of_linear_generators.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem sum_smul_derivation_apply_1 {β : Type} (d : β → Derivation ℚ K K) (s : Finset β) (a : β → K) (x : K) :
    (∑ b ∈ s, a b • d b) x = ∑ b ∈ s, a b * d b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem val_100 {F : Type} [Field F] (z : FieldValuedPoint K F) : z.val 1 = 1 := by
  rw [FieldValuedPoint.val, dif_pos z.A.one_mem]
  exact map_one z.φ

variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {o : Fin (r + 1)}

theorem geodesic_functional_estimate {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) {Φ : ω.GeneratingPointData o ξ}
    (hT : Φ.n = T.card) (hind : AlgebraicIndependent ℚ (combine_selected_coordinates c U ξ T)) (y : Y → Fin Φ.n → K)
    (hy0 : ∀ f m, y f m ≠ 0) {m : ℕ}
    (hm : Fintype.card (sta_100 γ r Y Φ.n) + 2 ≤ m)
    (log_height_le_of_size_bound : ∀ i, Alg_102 m (combine_selected_coordinates c U ξ T) (specialization_at_marked_point c ξ y i)) :
    ∃ (P : AbcStatement_1.Pair) (fin_110 : Fin P.n → Fin (P.M + 1)) (emb : P.K →+* K) (e : Fin P.n ≃ U ⊕ T)
      (u : Y → Fin P.n → P.K) (σ : T ≃ Fin Φ.n),
      Function.Injective emb ∧ height_index_condition (G m) P fin_110 ∧ GeometricAuxiliaryHypotheses.admissible_multi_index P fin_110 ∧
      (∀ i, emb (P.x (fin_110 i)) = combine_selected_coordinates c U ξ T (e i)) ∧
      (∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K F),
        logHeight (fun b => z.val (emb (P.x b))) ≤ ∑ i, logHeight₁ (z.val (specialization_at_marked_point c ξ y i))) ∧
      (∀ f s, Quo_100 1 P.x (u f s)) ∧
      (∀ f s, (∃ j : U, emb (u f s) = algebraMap k K (c j)) ∨ ∃ m, emb (u f s) = y f m) ∧
      ∀ f, eva_106 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * emb (P.der_117 (u f)) := by
  classical
  haveI := number_field_extension_of_intermediate.rational_scalar_tower (k := k) (K := K)
  have hrange : Set.range (fun t : exists_embedding_transcendental_image U T Y Φ.n => specialization_at_marked_point c ξ y t) = Set.range (combine_selected_coordinates c U ξ T) := by
    rw [combine_coordinates_reindex, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have h_loc_18073 : AlgebraicIndependent ℚ fun t : exists_embedding_transcendental_image U T Y Φ.n => specialization_at_marked_point c ξ y t := by
    rw [combine_coordinates_reindex]
    exact hind.comp _ (sum_complement_equiv U T Y Φ.n).symm.injective
  have h_loc_17598 : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (combine_selected_coordinates c U ξ T))) (specialization_at_marked_point c ξ y i) :=
    fun i => algebraic_of_bounded_size hind (log_height_le_of_size_bound i)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : exists_embedding_transcendental_image U T Y Φ.n => specialization_at_marked_point c ξ y t))
      (specialization_at_marked_point c ξ y i) := by
    rw [hrange]
    exact h_loc_17598
  obtain ⟨aev_100, h_loc_16134⟩ := exists_integral_trace_denominator (specialization_at_marked_point c ξ y) (exists_embedding_transcendental_image U T Y Φ.n) h_loc_18073 halg
  have h_loc_13225 : ∀ i, Alg_102 m (fun t : exists_embedding_transcendental_image U T Y Φ.n => specialization_at_marked_point c ξ y t) (specialization_at_marked_point c ξ y i) := fun i => by
    rw [combine_coordinates_reindex]
    exact alg_of_size_comp_equiv (sum_complement_equiv U T Y Φ.n).symm (log_height_le_of_size_bound i)
  have h_loc_24806 := derivation_independence_bound hL hG (specialization_at_marked_point c ξ y) (exists_embedding_transcendental_image U T Y Φ.n) aev_100 m hm h_loc_18073 h_loc_13225
  have h_loc_18213 : ∀ i, specialization_at_marked_point c ξ y i ≠ 0 →
      ((exists_embedding_tensor_retraction (specialization_at_marked_point c ξ y) ((Fintype.equivFin (sta_100 γ r Y Φ.n) i).succ) : _) : K) = specialization_at_marked_point c ξ y i := by
    intro i hi
    simp [exists_embedding_tensor_retraction, extend_finite_family, indexed_coordinate, hi]
  have hme_109 : ∀ s, specialization_at_marked_point c ξ y ((exists_embedding_transcendental_image U T Y Φ.n).equivFin.symm s) =
      combine_selected_coordinates c U ξ T ((sum_complement_equiv U T Y Φ.n).symm ((exists_embedding_transcendental_image U T Y Φ.n).equivFin.symm s)) :=
    fun s => congrFun (combine_coordinates_reindex y) _
  have h_loc_534 : ∀ s, specialization_at_marked_point c ξ y ((exists_embedding_transcendental_image U T Y Φ.n).equivFin.symm s) ≠ 0 := fun s => by
    rw [hme_109]; exact hind.ne_zero _
  have ring_hom_ext_of_surjective_mod : ∀ s, ∃ D : Derivation ℚ K K, ∀ x : gen (specialization_at_marked_point c ξ y),
      D (algebraMap (gen (specialization_at_marked_point c ξ y)) K x) = algebraMap (gen (specialization_at_marked_point c ξ y)) K (aev_100 s x) :=
    fun s => IntegralExtensions_2.exists_derivation_extension_of_char_zero (aev_100 s)
  choose IsHypersurfacePresentation h_loc_9617 using ring_hom_ext_of_surjective_mod
  have h_loc_15452 : ∀ s' s, IsHypersurfacePresentation s (specialization_at_marked_point c ξ y ((exists_embedding_transcendental_image U T Y Φ.n).equivFin.symm s')) = if s' = s then 1 else 0 := by
    intro s' s
    have h := congrArg (algebraMap (gen (specialization_at_marked_point c ξ y)) K) (h_loc_16134 s' s)
    have hx : algebraMap (gen (specialization_at_marked_point c ξ y)) K ((pair_of_derivation_basis (specialization_at_marked_point c ξ y) aev_100).x (height_index_map (exists_embedding_transcendental_image U T Y Φ.n) s')) =
        specialization_at_marked_point c ξ y ((exists_embedding_transcendental_image U T Y Φ.n).equivFin.symm s') := h_loc_18213 _ (h_loc_534 s')
    have h2 := (h_loc_9617 s ((pair_of_derivation_basis (specialization_at_marked_point c ξ y) aev_100).x (height_index_map (exists_embedding_transcendental_image U T Y Φ.n) s'))).trans h
    rw [hx] at h2
    rw [h2]
    by_cases hs : s' = s
    · rw [if_pos hs]
      exact (congrArg (algebraMap (gen (specialization_at_marked_point c ξ y)) K) (if_pos hs)).trans (map_one _)
    · rw [if_neg hs]
      exact (congrArg (algebraMap (gen (specialization_at_marked_point c ξ y)) K) (if_neg hs)).trans (map_zero _)
  set e : Fin (exists_embedding_transcendental_image U T Y Φ.n).card ≃ U ⊕ T := (exists_embedding_transcendental_image U T Y Φ.n).equivFin.symm.trans (sum_complement_equiv U T Y Φ.n).symm
    with he
  have h_loc_20214 : ∀ s, specialization_at_marked_point c ξ y ((exists_embedding_transcendental_image U T Y Φ.n).equivFin.symm s) = combine_selected_coordinates c U ξ T (e s) := hme_109
  have h_loc_21686 : ∀ a b, IsHypersurfacePresentation (e.symm b) (combine_selected_coordinates c U ξ T a) = if a = b then 1 else 0 := by
    intro a b
    have h := h_loc_15452 (e.symm a) (e.symm b)
    rw [h_loc_20214, Equiv.apply_symm_apply] at h
    rw [h]
    exact if_congr e.symm.injective.eq_iff rfl rfl
  have hchain : ∀ i (x : K), IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (combine_selected_coordinates c U ξ T))) x →
      Φ.D i x = ∑ t : T, Φ.D i (ξ t) * IsHypersurfacePresentation (e.symm (.inr t)) x := by
    intro i x hx
    let DomainScaleBound : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ - ∑ a : U ⊕ T, Φ.D i (combine_selected_coordinates c U ξ T a) • IsHypersurfacePresentation (e.symm a)
    have h_le_2598 : DomainScaleBound x = 0 := by
      refine IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (E := ℚ) (C := K) (K := K) DomainScaleBound ?_ hx
      rintro _ ⟨a, rfl⟩
      simp only [DomainScaleBound, Derivation.sub_apply, sum_smul_derivation_apply_1, h_loc_21686, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Derivation.coe_restrictScalars, sub_self]
    have h : Φ.D i x - ∑ a, Φ.D i (combine_selected_coordinates c U ξ T a) * IsHypersurfacePresentation (e.symm a) x = 0 := by
      rw [← sum_smul_derivation_apply_1]
      exact h_le_2598
    rw [sub_eq_zero.1 h, Fintype.sum_sum_type]
    simp [combine_selected_coordinates]
  obtain ⟨σ₀⟩ : Nonempty (T ≃ Fin Φ.n) := ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])⟩
  obtain ⟨u, h_arg_6372⟩ : ∃ u : Y → Fin (exists_embedding_transcendental_image U T Y Φ.n).card → gen (specialization_at_marked_point c ξ y), u = fun f s =>
      exists_embedding_tensor_retraction (specialization_at_marked_point c ξ y) ((Fintype.equivFin (sta_100 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ) := ⟨_, rfl⟩
  have hc0 : ∀ j : U, algebraMap k K (c j) ≠ 0 := fun j => hind.ne_zero (.inl j)
  have hu : ∀ f s, algebraMap (gen (specialization_at_marked_point c ξ y)) K (u f s) =
      Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) (e s) := by
    intro f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [h_arg_6372]
    dsimp only
    rw [ha]
    cases a with
    | inl j =>
      simp only [Sum.elim_inl, IntermediateField.algebraMap_apply]
      exact h_loc_18213 (Sum.inl (Sum.inl j.1)) (hc0 j)
    | inr t =>
      simp only [Sum.elim_inr, IntermediateField.algebraMap_apply]
      exact h_loc_18213 (Sum.inr (f, σ₀ t)) (show y f (σ₀ t) ≠ 0 from hy0 f (σ₀ t))
  refine ⟨pair_of_derivation_basis (specialization_at_marked_point c ξ y) aev_100, height_index_map (exists_embedding_transcendental_image U T Y Φ.n), algebraMap (gen (specialization_at_marked_point c ξ y)) K, e, u, σ₀,
    (algebraMap (gen (specialization_at_marked_point c ξ y)) K).injective, h_loc_24806, h_loc_16134, fun i => (h_loc_18213 _ (h_loc_534 i)).trans (h_loc_20214 i),
    ?_, ?_, ?_, ?_⟩
  ·
    intro F _ _ z
    refine (w_arith.V.PolynomialFieldExtensions.log_height_le_sum_log_height _).trans ?_
    rw [Fin.sum_univ_succ]
    have h0 : algebraMap (gen (specialization_at_marked_point c ξ y)) K ((pair_of_derivation_basis (specialization_at_marked_point c ξ y) aev_100).x 0) = 1 := by
      show extend_finite_family (specialization_at_marked_point c ξ y) 0 = 1
      simp [extend_finite_family]
    erw [h0]
    rw [val_100, logHeight₁_one, zero_add]
    refine le_of_eq_of_le (Equiv.sum_comp (Fintype.equivFin (sta_100 γ r Y Φ.n)) (fun b =>
      logHeight₁ (z.val (algebraMap (gen (specialization_at_marked_point c ξ y)) K ((pair_of_derivation_basis (specialization_at_marked_point c ξ y) aev_100).x b.succ))))).symm
      (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : specialization_at_marked_point c ξ y i = 0
    · have h1 : algebraMap (gen (specialization_at_marked_point c ξ y)) K
          ((pair_of_derivation_basis (specialization_at_marked_point c ξ y) aev_100).x ((Fintype.equivFin (sta_100 γ r Y Φ.n)) i).succ) = 1 := by
        show extend_finite_family (specialization_at_marked_point c ξ y) ((Fintype.equivFin (sta_100 γ r Y Φ.n)) i).succ = 1
        simp [extend_finite_family, indexed_coordinate, hi]
      rw [h1, val_100, logHeight₁_one]
      exact zero_le_logHeight₁ _
    · exact le_of_eq (congrArg (fun x => logHeight₁ (z.val x)) (h_loc_18213 i hi))
  ·
    intro f s
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin ((pair_of_derivation_basis (specialization_at_marked_point c ξ y) aev_100).M + 1), u f s = (pair_of_derivation_basis (specialization_at_marked_point c ξ y) aev_100).x b₀ :=
      ⟨(Fintype.equivFin (sta_100 γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ,
        by rw [h_arg_6372]; rfl⟩
    refine ⟨X b₀, 1, ⟨by simp, by rw [support_X]; simp⟩, ⟨by simp, by simp⟩, by simp, ?_⟩
    rw [hb₀, map_one, one_mul, aeval_X]
  ·
    intro f s
    have h := hu f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [ha] at h
    cases a with
    | inl j => exact .inl ⟨j, h⟩
    | inr t => exact .inr ⟨σ₀ t, h⟩
  ·
    intro f
    have exh_100 : algebraMap (gen (specialization_at_marked_point c ξ y)) K ((pair_of_derivation_basis (specialization_at_marked_point c ξ y) aev_100).der_117 (u f)) =
        (Matrix.of fun a b : U ⊕ T => IsHypersurfacePresentation (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det := by
      show algebraMap (gen (specialization_at_marked_point c ξ y)) K (Matrix.of fun i j => aev_100 j (u f i) / u f i).det = _
      rw [RingHom.map_det]
      conv_lhs => rw [← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext a b
      have h1 := hu f (e.symm a)
      rw [Equiv.apply_symm_apply] at h1
      simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
      rw [← h1]
      exact congrArg (· / _) (h_loc_9617 (e.symm b) (u f (e.symm a))).symm
    have h_loc_3813 : (Matrix.of fun a b : U ⊕ T => IsHypersurfacePresentation (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det =
        (∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => IsHypersurfacePresentation (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det := by
      set N := Matrix.of fun a b : U ⊕ T => IsHypersurfacePresentation (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a with hN
      have h12 : N.toBlocks₁₂ = 0 := by
        ext j t
        have h := h_loc_21686 (.inl j) (.inr t)
        simp only [combine_selected_coordinates, Sum.elim_inl] at h
        simp [N, Matrix.toBlocks₁₂, h]
      have h_loc_5274 : N.toBlocks₁₁ = Matrix.diagonal fun j : U => (algebraMap k K (c j))⁻¹ := by
        ext j j'
        have h := h_loc_21686 (.inl j) (.inl j')
        simp only [combine_selected_coordinates, Sum.elim_inl] at h
        by_cases hj : j = j'
        · subst hj
          simp [N, Matrix.toBlocks₁₁, h]
        · simp [N, Matrix.toBlocks₁₁, h, hj]
      have h_loc_5346 : N.toBlocks₂₂ = Matrix.of fun t t' : T => IsHypersurfacePresentation (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t) := by
        ext t t'
        simp [N, Matrix.toBlocks₂₂]
      rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂, h_loc_5274, h_loc_5346, Matrix.det_diagonal]
    have h_loc_24867 : eva_106 Φ (y f) =
        (Matrix.of fun t t' : T => IsHypersurfacePresentation (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det *
          (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det := by
      have hB : (Matrix.of fun m i' : Fin Φ.n => IsHypersurfacePresentation (e.symm (.inr (σ₀.symm i'))) (y f m) / y f m) =
          (Matrix.of fun t t' : T => IsHypersurfacePresentation (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).submatrix σ₀.symm σ₀.symm := by
        ext m i'
        simp
      rw [← Matrix.det_submatrix_equiv_self σ₀.symm
        (Matrix.of fun t t' : T => IsHypersurfacePresentation (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)), ← hB, ← Matrix.det_mul]
      unfold eva_106
      congr 1
      ext m i
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [hchain i (y f m) (h_loc_17598 (.inr (f, m))), Finset.sum_div, ← σ₀.symm.sum_comp]
      refine Finset.sum_congr rfl fun i' _ => ?_
      ring
    have height_bound_prod : (∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hc0 j)
    have key : eva_106 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * ((∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => IsHypersurfacePresentation (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
      rw [h_loc_24867]
      calc _ = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
            (((∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹) *
              (Matrix.of fun t t' : T => IsHypersurfacePresentation (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
            rw [height_bound_prod]; ring
        _ = _ := by ring
    rw [← h_loc_3813, ← exh_100] at key
    exact key

end Corollaries_1.LogCotangent_1.growth_duality_lift.Fra_100
