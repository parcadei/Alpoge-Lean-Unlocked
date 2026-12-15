module
public import P.EvalHomogeneousMul_M84204
public import P.MemThetaIdealIff_M84338
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual.ideal_norm_bound

open MvPolynomial

section number_field_polynomial_hypothesis_2

variable {ι R : Type} [CommRing R]

def selected_monomial_transform (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ d ∈ Finset.range (N + 1), X i₀ ^ (N - d) * homogeneousComponent d P

theorem selected_monomial_homogeneous (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    (selected_monomial_transform i₀ N P).IsHomogeneous N := by
  apply IsHomogeneous.sum
  intro d hd
  have hd' : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have h := (isHomogeneous_X_pow i₀ (N - d)).mul (homogeneousComponent_isHomogeneous d P)
  rwa [Nat.sub_add_cancel hd'] at h

theorem evaluation_compatible_of_normalized {S : Type} [CommRing S] [Algebra R S] (i₀ : ι) {N : ℕ} {P : MvPolynomial ι R}
    (hN : P.totalDegree ≤ N) (v : ι → S) (wed_100 : v i₀ = 1) : aeval v (selected_monomial_transform i₀ N P) = aeval v P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  simp only [selected_monomial_transform, map_sum, map_mul, map_pow, aeval_X, wed_100, one_pow, one_mul]
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hN), Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
  intro d hd
  rw [homogeneousComponent_eq_zero d P (by simp at hd; omega), map_zero]

theorem map_homogeneous_component_1 {R' : Type} [CommRing R'] (f : R →+* R') (d : ℕ) (P : MvPolynomial ι R) :
    map f (homogeneousComponent d P) = homogeneousComponent d (map f P) := by
  ext m
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

theorem map_selected_monomial_transform {R' : Type} [CommRing R'] (f : R →+* R') (i₀ : ι) (N : ℕ) (P : MvPolynomial ι R) :
    map f (selected_monomial_transform i₀ N P) = selected_monomial_transform i₀ N (map f P) := by
  simp only [selected_monomial_transform, map_sum, map_mul, map_pow, map_X, map_homogeneous_component_1]

end number_field_polynomial_hypothesis_2

section Cone

variable {ι : Type}

theorem coeff_eval_eq_homogeneous_component {L E : Type} [CommRing L] [CommRing E] (f : L →+* E) (v : ι → E) (P : MvPolynomial ι L)
    (d : ℕ) : (eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P).coeff d =
      eval₂ f v (homogeneousComponent d P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m r =>
    have hP : homogeneousComponent d (monomial m r) = if m.degree = d then monomial m r else 0 := by
      ext n
      rw [coeff_homogeneousComponent, coeff_monomial]
      by_cases hmn : m = n
      · subst hmn
        by_cases h : m.degree = d <;> simp [h, coeff_monomial]
      · by_cases h : m.degree = d <;> simp [h, hmn, coeff_monomial]
    have exists_weighted_homogeneous_monic_relation : m.degree = ∑ i ∈ m.support, m i := rfl
    have height_bound_prod : (m.prod fun c e => (Polynomial.X * Polynomial.C (v c)) ^ e) =
        Polynomial.C (m.prod fun c e => v c ^ e) * Polynomial.X ^ m.degree := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_pow,
        ← map_prod, exists_weighted_homogeneous_monic_relation]
      ring
    rw [hP, eval₂_monomial, height_bound_prod, RingHom.comp_apply, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    by_cases h : m.degree = d
    · rw [if_pos h.symm, if_pos h, eval₂_monomial]
    · rw [if_neg (Ne.symm h), if_neg h, eval₂_zero]
  | add p q hp hq => simp only [eval₂_add, Polynomial.coeff_add, hp, hq, map_add]

theorem eval_eq_zero_iff_mem_of_homogeneous {L E : Type} [Field L] [Field E] (f : L →+* E) (v : ι → E)
    (I : Ideal (MvPolynomial ι L)) (hhom : ∀ P ∈ I, ∀ d, homogeneousComponent d P ∈ I)
    (hrel : ∀ P d, P.IsHomogeneous d → (eval₂ f v P = 0 ↔ P ∈ I)) (P : MvPolynomial ι L) :
    eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P = 0 ↔
      P ∈ I := by
  classical
  set Q := eval₂ (Polynomial.C.comp f) (fun c => Polynomial.X * Polynomial.C (v c)) P with hQ
  have is_unit_of_matrix_base_change : eval₂ ((algebraMap E (RatFunc E)).comp f) (fun c => RatFunc.X * algebraMap E (RatFunc E) (v c)) P =
      algebraMap (Polynomial E) (RatFunc E) Q := by
    rw [hQ, eval₂_comp_left]
    congr 1
    funext c
    simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    exact mul_comm _ _
  rw [is_unit_of_matrix_base_change, map_eq_zero_iff _ (RatFunc.algebraMap_injective E)]
  constructor
  · intro h0
    rw [← sum_homogeneousComponent P]
    refine Ideal.sum_mem _ fun d _ => (hrel _ d (homogeneousComponent_isHomogeneous d P)).1 ?_
    rw [← coeff_eval_eq_homogeneous_component, ← hQ, h0, Polynomial.coeff_zero]
  · intro hP
    ext d
    rw [Polynomial.coeff_zero, hQ, coeff_eval_eq_homogeneous_component]
    exact (hrel _ d (homogeneousComponent_isHomogeneous d P)).2 (hhom P hP d)

end Cone

section Constants

variable {ι : Type}

theorem mem_of_fixed_by_automorphisms (L : IntermediateField ℚ base_field) (c : base_field)
    (h : ∀ σ : base_field ≃ₐ[ℚ] base_field, (∀ l ∈ L, σ l = l) → σ c = c) : c ∈ L := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  exact h σ fun l hl => by simpa using (mem_fixingSubgroup_iff _).1 hσ l hl

theorem map_mem_span_range_3 (L : IntermediateField ℚ base_field) (G : Set (MvPolynomial ι base_field)) (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L)
    (σ : base_field →+* base_field) (hσ : ∀ l ∈ L, σ l = l) : ∀ P ∈ Ideal.span G, map σ P ∈ Ideal.span G := by
  intro P hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    have h : map σ P = P := by
      ext m
      rw [coeff_map, hσ _ (hG P hP m)]
    rw [h]
    exact Ideal.subset_span hP
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul a P _ hP => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hP

theorem descent_of_stable_homogeneous_ideal {E : Type} [Field E] [Algebra base_field E] (L : IntermediateField ℚ base_field) (x : ι → E) (i₀ : ι)
    (hx₀ : x i₀ = 1) (I : Ideal (MvPolynomial ι base_field)) (hI : ∀ P d, P.IsHomogeneous d → (aeval x P = 0 ↔ P ∈ I))
    (hstab : ∀ σ : base_field →+* base_field, (∀ l ∈ L, σ l = l) → ∀ P ∈ I, map σ P ∈ I) (r s : MvPolynomial ι L) (c : base_field)
    (hs : aeval x (map (algebraMap L base_field) s) ≠ 0)
    (h : aeval x (map (algebraMap L base_field) r) = algebraMap base_field E c * aeval x (map (algebraMap L base_field) s)) :
    c ∈ L := by
  classical
  set a := algebraMap L base_field
  set P : MvPolynomial ι base_field := map a r - C c * map a s with h_loc_20177
  have hP0 : aeval x P = 0 := by simp [h_loc_20177, h, aeval_C]
  set N := P.totalDegree
  have hH : selected_monomial_transform i₀ N P ∈ I :=
    (hI _ N (selected_monomial_homogeneous i₀ N P)).1 (by rw [evaluation_compatible_of_normalized i₀ le_rfl x hx₀, hP0])
  apply mem_of_fixed_by_automorphisms L c
  intro σ hσ
  have hσ' : ∀ l ∈ L, (σ : base_field →+* base_field) l = l := hσ
  have h_loc_12162 := hstab _ hσ' _ hH
  rw [map_selected_monomial_transform] at h_loc_12162
  have exists_weighted_homogeneous_monic_relation : (map (σ : base_field →+* base_field) P).totalDegree ≤ N :=
    totalDegree_le_of_support_subset (support_map_subset _ _)
  have h0 := (hI _ N (selected_monomial_homogeneous i₀ N _)).2 h_loc_12162
  rw [evaluation_compatible_of_normalized i₀ exists_weighted_homogeneous_monic_relation x hx₀] at h0
  have h_loc_16077 : (σ : base_field →+* base_field).comp a = a := by
    ext l
    exact hσ l l.2
  have h_loc_12602 : map (σ : base_field →+* base_field) P = map a r - C (σ c) * map a s := by
    simp only [h_loc_20177, map_sub, map_mul, map_C, map_map, h_loc_16077]
    rfl
  rw [h_loc_12602] at h0
  simp only [map_sub, map_mul, aeval_C] at h0
  rw [h] at h0
  have h1 : (algebraMap base_field E c - algebraMap base_field E (σ c)) * aeval x (map a s) = 0 := by
    rw [← h0]
    ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact ((algebraMap base_field E).injective (sub_eq_zero.1 h2)).symm
  · exact absurd h2 hs

end Constants

section Field

def lift_intermediate_field {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) : K →+* E where
  toFun k := (hK k).choose
  map_one' := e.injective (by rw [(hK 1).choose_spec, map_one]; rfl)
  map_mul' k l := e.injective (by rw [map_mul, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)
  map_zero' := e.injective (by rw [(hK 0).choose_spec, map_zero]; rfl)
  map_add' k l := e.injective (by rw [map_add, (hK _).choose_spec, (hK _).choose_spec, (hK _).choose_spec]; rfl)

theorem embedding_apply_chosen_preimage {L E F : Type} [Field L] [Field E] [Field F] [Algebra L F] (e : E →+* F) (K : IntermediateField L F)
    (hK : ∀ k : K, ∃ a, e a = k) (k : K) : e (lift_intermediate_field e K hK k) = k :=
  (hK k).choose_spec

end Field

section Relations

variable [Algebra base_field ℂ] {g M : ℕ}

theorem mem_period_ideal_iff_map (τ : Matrix (Fin g) (Fin g) ℂ) {L : Type} [Field L] (a : L →+* base_field)
    (P : MvPolynomial (Der_100 g M) L) :
    P ∈ period_relation_ideal L ((algebraMap base_field ℂ).comp a) τ M ↔
      map a P ∈ period_relation_ideal base_field (algebraMap base_field ℂ) τ M := by
  simp only [period_relation_ideal, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_assoc]

theorem period_relation_ideal_comparison (τ : Matrix (Fin g) (Fin g) ℂ) (L : IntermediateField ℚ base_field)
    (G : Set (MvPolynomial (Der_100 g M) base_field))
    (hgen : Ideal.span G = period_relation_ideal base_field (algebraMap base_field ℂ) τ M)
    (hC : period_relation_ideal ℂ (RingHom.id ℂ) τ M ≤
      Ideal.map (map (algebraMap base_field ℂ)) (period_relation_ideal base_field (algebraMap base_field ℂ) τ M))
    (hG : ∀ P ∈ G, ∀ m, P.coeff m ∈ L) :
    period_relation_ideal_base_change L ((algebraMap base_field ℂ).comp (algebraMap L base_field)) τ M := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [period_relation_ideal, RingHom.mem_ker, coe_eval₂Hom, eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  · refine hC.trans ?_
    rw [← hgen, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨P, hP, rfl⟩
    have h_loc_16179 : (P.coeffs : Set base_field) ⊆ Set.range (algebraMap L base_field) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hG P hP m⟩, rfl⟩
    obtain ⟨P', rfl⟩ := mem_range_map_iff_coeffs_subset.2 h_loc_16179
    rw [map_map]
    apply Ideal.mem_map_of_mem
    rw [mem_period_ideal_iff_map, ← hgen]
    exact Ideal.subset_span hP

end Relations

theorem number_field_condition_of_differential_generation (hgen : period_relation_ideal_le_base_change) : descent_hypothesis := by
  intro h_mem_1423 h_mem_1736 _ g M hM τ hEven hτ E _ _ x hx hg S
  classical
  obtain ⟨eva_108, -, -, h_loc_17519, -, hdiff⟩ := h_mem_1423 g M hM τ hEven hτ
  have h_loc_19289 := hgen g M τ hg hM hτ eva_108 h_loc_17519 fun c => (hdiff c).1
  obtain ⟨G, hG⟩ : (period_relation_ideal base_field (algebraMap base_field ℂ) τ M).FG := IsNoetherian.noetherian _
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Der_100 g M → base_field, embedded_coordinate_condition (algebraMap base_field ℂ) (theta_value_at_level M τ) y₀ := by
    obtain ⟨y₀, hy₀⟩ := hτ.2 M 0 hM
    have hper : eve_101 τ 0 = 0 := by
      funext j
      simp [eve_101, Matrix.mulVec, dotProduct]
    rw [hper] at hy₀
    exact ⟨y₀, hy₀⟩
  obtain ⟨κ, hκ⟩ := hy₀
  obtain ⟨h_loc_4676, h_loc_21639⟩ : ∃ ζ : base_field, IsPrimitiveRoot ζ (M ^ 2) := by
    haveI : NeZero ((M ^ 2 : ℕ) : base_field) := ⟨by exact_mod_cast (pow_pos hM 2).ne'⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (M ^ 2) base_field)
      (by rw [Polynomial.degree_cyclotomic]; exact_mod_cast (Nat.totient_pos.2 (pow_pos hM 2)).ne')
    exact ⟨ζ, Polynomial.isRoot_cyclotomic_iff.1 hζ⟩
  have hrep : ∀ e : E, ∃ r t : MvPolynomial (Der_100 g M) base_field, e = aeval x r / aeval x t := fun e =>
    (IntermediateField.mem_adjoin_range_iff (F := base_field) x e).1 (hx.1 ▸ IntermediateField.mem_top)
  choose num den hnd using hrep
  let T : Finset base_field := G.biUnion coeffs ∪ Finset.univ.image y₀ ∪ {h_loc_4676} ∪
    S.biUnion fun e => (num e).coeffs ∪ (den e).coeffs
  let L : IntermediateField ℚ base_field := IntermediateField.adjoin ℚ (T : Set base_field)
  haveI : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  haveI : NumberField L := {}
  have hT : ∀ c ∈ T, c ∈ L := fun c hc => IntermediateField.subset_adjoin ℚ _ hc
  have h_loc_13827 : ∀ P : MvPolynomial (Der_100 g M) base_field, (∀ c ∈ P.coeffs, c ∈ T) → ∀ m, P.coeff m ∈ L := by
    intro P hP m
    by_cases h0 : P.coeff m = 0
    · rw [h0]
      exact zero_mem _
    · exact hT _ (hP _ (coeff_mem_coeffs m h0))
  have hlift : ∀ P : MvPolynomial (Der_100 g M) base_field, (∀ m, P.coeff m ∈ L) →
      ∃ P' : MvPolynomial (Der_100 g M) L, map (algebraMap L base_field) P' = P := by
    intro P hP
    have h_loc_16179 : (P.coeffs : Set base_field) ⊆ Set.range (algebraMap L base_field) := by
      intro c hc
      obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, hP m⟩, rfl⟩
    exact mem_range_map_iff_coeffs_subset.2 h_loc_16179
  have h_loc_23519 : ∀ P ∈ (G : Set (MvPolynomial (Der_100 g M) base_field)), ∀ m, P.coeff m ∈ L := fun P hP =>
    h_loc_13827 P fun c hc => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨P, hP, hc⟩)))
  letI h_arg_6578 : Algebra L (RatFunc E) :=
    ((algebraMap E (RatFunc E)).comp ((algebraMap base_field E).comp (algebraMap L base_field))).toAlgebra
  let ρ : MvPolynomial (Der_100 g M) L →ₐ[L] RatFunc E :=
    aeval fun c => RatFunc.X * algebraMap E (RatFunc E) (x c)
  have hcone : period_evaluation_compatible L ((algebraMap base_field ℂ).comp (algebraMap L base_field)) τ M (RatFunc E) ρ := by
    ext P
    rw [RingHom.mem_ker]
    refine eval_eq_zero_iff_mem_of_homogeneous ((algebraMap base_field E).comp (algebraMap L base_field)) x _ ?_ ?_ P
    · intro P hP d
      exact matrix_field_property g M hg L _ τ hτ.1 P hP d
    · intro P d h_loc_13041
      rw [mem_period_ideal_iff_map, ← hx.2.2 _ d (h_loc_13041.map _), aeval_def, eval₂_map]
  have h_loc_12721 : ∀ c, ρ (X c) / ρ (X (standard_derivation_conditions hM)) = algebraMap E (RatFunc E) (x c) := by
    intro c
    simp only [ρ, aeval_X, hx.2.1, map_one, mul_one]
    exact mul_div_cancel_left₀ _ RatFunc.X_ne_zero
  have hi : (fun c => ρ (X c) / ρ (X ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : Der_100 g M))) =
      fun c => algebraMap E (RatFunc E) (x c) := funext h_loc_12721
  have h_iff_23 : ∀ k ∈ evaluation_field hM ρ, ∃ r t : MvPolynomial (Der_100 g M) L,
      k = algebraMap E (RatFunc E) (eval₂ ((algebraMap base_field E).comp (algebraMap L base_field)) x r) /
        algebraMap E (RatFunc E) (eval₂ ((algebraMap base_field E).comp (algebraMap L base_field)) x t) := by
    intro k hk
    rw [evaluation_field, hi] at hk
    obtain ⟨r, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff (F := L) _ k).1 hk
    refine ⟨r, t, ?_⟩
    rw [aeval_def, aeval_def, eval₂_comp_left, eval₂_comp_left]
    rfl
  have hK : ∀ k : evaluation_field hM ρ, ∃ b, algebraMap E (RatFunc E) b = k := by
    rintro ⟨k, hk⟩
    obtain ⟨r, t, rfl⟩ := h_iff_23 k hk
    exact ⟨_, map_div₀ _ _ _⟩
  let ψ : evaluation_field hM ρ →+* E := lift_intermediate_field (algebraMap E (RatFunc E)) _ hK
  have hψ : ∀ k, algebraMap E (RatFunc E) (ψ k) = k := embedding_apply_chosen_preimage _ _ hK
  have h_loc_5786 : ψ.comp (algebraMap L (evaluation_field hM ρ)) = (algebraMap base_field E).comp (algebraMap L base_field) := by
    ext l
    apply (algebraMap E (RatFunc E)).injective
    rw [RingHom.comp_apply, hψ]
    rfl
  have h_loc_4689 : ∀ c, ψ (evaluation_coordinate hM ρ c) = x c := by
    intro c
    apply (algebraMap E (RatFunc E)).injective
    rw [hψ]
    exact h_loc_12721 c
  have h_loc_18912 : ∀ P : MvPolynomial (Der_100 g M) L,
      ψ (aeval (evaluation_coordinate hM ρ) P) = eval₂ ((algebraMap base_field E).comp (algebraMap L base_field)) x P := by
    intro P
    rw [aeval_def, eval₂_comp_left, h_loc_5786]
    congr 1
    funext c
    exact h_loc_4689 c
  have h_loc_407 : ProperFlatModel (algebraMap L base_field) ψ := by
    refine h_mem_1736 L (evaluation_field hM ρ) E (algebraMap L base_field) ψ ?_ h_loc_5786 ?_
    · intro k hk
      have hint : IsIntegral base_field (ψ k) := by
        obtain ⟨p, projection_intertwines_matrix, hp⟩ := hk
        refine ⟨p.map (algebraMap L base_field), projection_intertwines_matrix.map _, ?_⟩
        rw [Polynomial.eval₂_map, ← h_loc_5786, ← Polynomial.hom_eval₂, hp, map_zero]
      obtain ⟨c, hc⟩ : ψ k ∈ (algebraMap base_field E).range :=
        minpoly.mem_range_of_degree_eq_one (A := base_field) (x := ψ k)
          (IsAlgClosed.degree_eq_one_of_irreducible base_field (minpoly.irreducible hint))
      obtain ⟨r, t, exists_log_height_bound_of_monic⟩ := h_iff_23 k k.2
      have h_loc_9213 : ψ k = eval₂ ((algebraMap base_field E).comp (algebraMap L base_field)) x r /
          eval₂ ((algebraMap base_field E).comp (algebraMap L base_field)) x t := by
        apply (algebraMap E (RatFunc E)).injective
        rw [hψ, map_div₀]
        exact exists_log_height_bound_of_monic
      by_cases ht : eval₂ ((algebraMap base_field E).comp (algebraMap L base_field)) x t = 0
      · rw [ht, div_zero] at h_loc_9213
        exact ⟨0, ψ.injective (by rw [h_loc_9213, map_zero, map_zero])⟩
      · have extension_size_le : c ∈ L := by
          refine descent_of_stable_homogeneous_ideal L x (standard_derivation_conditions hM) hx.2.1 _ (fun P d hP => hx.2.2 P d hP) ?_ r t c ?_ ?_
          · intro σ hσ P hP
            rw [← hG] at hP ⊢
            exact map_mem_span_range_3 L _ h_loc_23519 σ hσ P hP
          · rwa [aeval_def, eval₂_map]
          · rw [aeval_def, eval₂_map, aeval_def, eval₂_map]
            exact ((eq_div_iff ht).1 (hc.trans h_loc_9213)).symm
        refine ⟨⟨c, extension_size_le⟩, ψ.injective ?_⟩
        rw [← RingHom.comp_apply ψ, h_loc_5786]
        exact hc
    · rw [eq_top_iff, ← hx.1]
      apply IntermediateField.adjoin_le_iff.2
      rintro _ ⟨c, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨evaluation_coordinate hM ρ c, h_loc_4689 c⟩
  have hS : (S : Set E) ⊆ Set.range ψ := by
    intro e he
    have hmem : ∀ c ∈ (num e).coeffs ∪ (den e).coeffs, c ∈ T := fun c hc =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, hc⟩)
    obtain ⟨r, hr⟩ := hlift _ (h_loc_13827 _ fun c hc => hmem c (Finset.mem_union_left _ hc))
    obtain ⟨t, ht⟩ := hlift _ (h_loc_13827 _ fun c hc => hmem c (Finset.mem_union_right _ hc))
    refine ⟨aeval (evaluation_coordinate hM ρ) r / aeval (evaluation_coordinate hM ρ) t, ?_⟩
    rw [map_div₀, h_loc_18912, h_loc_18912]
    conv_rhs => rw [hnd e, ← hr, ← ht, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have h_mem_2302 : h_loc_4676 ∈ L := hT _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hyL : ∀ c, y₀ c ∈ L := fun c =>
    hT _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ c)))))
  refine ⟨L, inferInstance, inferInstance, algebraMap L base_field, fun c => ⟨y₀ c, hyL c⟩, RatFunc E, inferInstance,
    h_arg_6578, ρ, ψ, ⟨κ, hκ⟩, ⟨⟨h_loc_4676, h_mem_2302⟩, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L base_field) h_loc_21639
      (algebraMap L base_field).injective⟩,
    period_relation_ideal_comparison τ L _ hG h_loc_19289 h_loc_23519, hcone, h_loc_407, hS, h_loc_4689⟩

end w_arith.AbelianHeights_1.Dual.ideal_norm_bound

namespace w_arith.AbelianHeights_1.Dual

public theorem number_field_condition_holds : descent_hypothesis :=
  ideal_norm_bound.number_field_condition_of_differential_generation ideal_norm_bound.differential_polynomial_generation

end w_arith.AbelianHeights_1.Dual
