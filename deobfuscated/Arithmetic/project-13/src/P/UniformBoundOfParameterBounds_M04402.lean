import P.EffectiveFormBoundMono_M25236
import P.EffectiveFormBoundMono_M51896

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open Fintype (card)

namespace mv_polynomial_coefficient_condition_1

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def cyc_100 [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem eval_split_eq_aeval {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem uni_113 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, coeff_coeff_sum_alg_equiv] at hγ
  have h := support_coord_le_total_degree _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem sum_coefficient_height_split (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, coefficient_height ((split P).coeff β) ≤ coefficient_height P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (coefficient_height_rename_le Sum.swap P)
  unfold coefficient_height
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl fun x _ => by rw [split, coeff_coeff_sum_alg_equiv]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, coeff_coeff_sum_alg_equiv] at h
        exact mem_support_iff.mpr h

theorem bounded_cyclotomic_substitution [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : Bounded_1 g P) :
    Bounded_1 (g + card Ψ * (g * e)) (cyc_100 g num den P) := by
  have h_loc_5629 : ∀ β ∈ (split P).support,
      Bounded_1 (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := bounded_finset_prod Finset.univ (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := mv_polynomial_mul_bounded_add (bounded_pow_1 (hnd f).1 (β f)) (bounded_pow_1 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((uni_113 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, Bounded_1 g ((split P).coeff β) := fun β =>
    bounded_sum_equiv_coeff_2 (bounded_rename_of_le hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (h_loc_5629 β hβ).1)
  · change coefficient_height _ ≤ _
    calc coefficient_height (cyc_100 g num den P)
        ≤ ∑ β ∈ (split P).support, coefficient_height ((split P).coeff β) * 2 ^ (card Ψ * (g * e)) :=
          (coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum fun β hβ =>
            (coefficient_height_mul_le _ _).trans (Nat.mul_le_mul_left _ (h_loc_5629 β hβ).2))
      _ ≤ coefficient_height P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (sum_coefficient_height_split P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem aeval_clear_denominators [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (cyc_100 g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← eval_split_eq_aeval, eval₂_eq', cyc_100, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((uni_113 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end mv_polynomial_coefficient_condition_1

open mv_polynomial_coefficient_condition_1 in
theorem polynomial_coefficients_satisfy_condition : mv_polynomial_coefficient_condition_1 := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ h_ne_zero_368
  choose num den hnum hden eva_108 hrel using hq
  have hnd : ∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => eva_108 f)
  refine ⟨cyc_100 g num den P, cyc_100 g num den Q, effective_form_bound_mono hsize (bounded_cyclotomic_substitution hnd hP),
    effective_form_bound_mono hsize (bounded_cyclotomic_substitution hnd hQ), ?_, ?_⟩
  · rw [aeval_clear_denominators w q hrel hQ.1]
    exact mul_ne_zero hD h_ne_zero_368
  · rw [aeval_clear_denominators w q hrel hQ.1, aeval_clear_denominators w q hrel hP.1]
    field_simp

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_1
open Fintype (card)

namespace polynomial_atlas_condition_6

variable {τ Ψ : Type} [Fintype Ψ]

def cyc_100 (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem exists_filtered_matrix_family {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem aeval_clear_denominators {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (cyc_100 g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [cyc_100, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (support_coord_le_total_degree h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [exists_filtered_matrix_family, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem bounded_support_monomial {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : Bounded_1 g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change coefficient_height _ ≤ _
    rw [coefficient_height_monomial_le]
    simpa using Nat.one_le_two_pow

theorem bounded_pow_mul_pow {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : Bounded_1 e num)
    (hd : Bounded_1 e den)
    (hk : k ≤ g) : Bounded_1 (g * e) (num ^ k * den ^ (g - k)) := by
  have := mv_polynomial_mul_bounded_add (bounded_pow_1 hn k) (bounded_pow_1 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem bounded_sum_const_mul {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, Bounded_1 G (T a)) :
    Bounded_1 (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change coefficient_height _ ≤ _
    have h_loc_5629 : ∀ a ∈ s, coefficient_height (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (coefficient_height_mul_le _ _).trans ?_
      rw [C_apply, coefficient_height_monomial_le]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc coefficient_height (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (coefficient_height_sum_le_2 _ _).trans (Finset.sum_le_sum h_loc_5629)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem bounded_cyclotomic_substitution {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : Bounded_1 g h) :
    Bounded_1 (g + (g + card Ψ * (g * e))) (cyc_100 g num den h) := by
  refine bounded_sum_const_mul h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    mv_polynomial_mul_bounded_add (bounded_support_monomial hh.1 ha) ?_
  have := bounded_finset_prod (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      bounded_pow_mul_pow (hnd f).1 (hnd f).2 ((support_coord_le_total_degree h ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end polynomial_atlas_condition_6

theorem polynomial_atlas_condition_holds : polynomial_atlas_condition_6 := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw h_arg_8866 h hh h0
  have hK := polynomial_atlas_condition_6.aeval_clear_denominators num den hh.1 y q fun f => (hy f).2
  have hS := polynomial_atlas_condition_6.aeval_clear_denominators num den hh.1 w q' fun f => (hw f).2
  have hB : Bounded_1 (2 * (g + 1) * (card Ψ * e + 1)) (polynomial_atlas_condition_6.cyc_100 g num den h) :=
    effective_form_bound_mono (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (polynomial_atlas_condition_6.bounded_cyclotomic_substitution num den hnd hh)
  have h1 := h_arg_8866 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open w_arith.One

namespace coordinate_data_map_compatibility
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem map_derivation_coefficient_det {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    row_100 (M.map f) τ i l = f (row_100 M τ i l) :=
  lead_map f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : AnalyticLocalSection σ s s' r)
  (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem derivative_product_mem_filtered_ring : κ.filtered_piece_le_homogeneous_image (z.map f) = (κ.filtered_piece_le_homogeneous_image z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [AnalyticLocalSection.filtered_piece_le_homogeneous_image, IndexedCoordinateData.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem subset_coordinate_map (i : Fin (s + r + 1)) : κ.subset_coordinate_polynomial (z.map f) i = f (κ.subset_coordinate_polynomial z i) := by
  unfold AnalyticLocalSection.subset_coordinate_polynomial
  rw [derivative_product_mem_filtered_ring, lead_map]

omit [Fintype σ] [DecidableEq σ] in
theorem exists_base_change_morphism : κ.exists_valuation_adapted_coordinates (z.map f) = f (κ.exists_valuation_adapted_coordinates z) := by
  unfold AnalyticLocalSection.exists_valuation_adapted_coordinates
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem map_matrix_generator (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem snoc_matrix_entry (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [IndexedCoordinateData.map]

end coordinate_data_map_compatibility

open coordinate_data_map_compatibility in
theorem polynomial_specialization_condition_holds : coordinate_data_map_compatibility := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨subset_coordinate_map f κ z, exists_base_change_morphism f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [AnalyticLocalSection.eval2_pderiv_sum_smul_map, map_matrix_generator, subset_coordinate_map, exists_base_change_morphism, derivative_product_mem_filtered_ring, map_derivation_coefficient_det, snoc_matrix_entry, lead_map,
          apply_ite f, map_ofNat]
  · simp [AnalyticLocalSection.local_exponent_sum_sub_correction, map_matrix_generator, subset_coordinate_map, map_prod]

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData

end

end

namespace w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
open w_arith.One
open Fintype (card)

namespace polynomial_fiber_condition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def exists_analytic_spanning_family (κ : AnalyticLocalSection σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem analytic_section_encoding_injective : Function.Injective (exists_analytic_spanning_family : AnalyticLocalSection σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [exists_analytic_spanning_family, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def substitution_index_data (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem encoding_mem_of_weight_bound {W : ℕ} {κ : AnalyticLocalSection σ s s' r} (h : κ.valuation_weight_bound W) :
    exists_analytic_spanning_family κ ∈ substitution_index_data σ s s' r W := by
  simp only [substitution_index_data, exists_analytic_spanning_family, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
      Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega

theorem card_equiv_le_factorial : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem card_section_encodings_le (W : ℕ) : (substitution_index_data σ s s' r W).card ≤ monomial_count_bound_1 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have h_loc_14752 : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, h_loc_14752, Finset.prod_const, Finset.card_univ, hN]
  simp only [substitution_index_data, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
      Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := card_equiv_le_factorial (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold monomial_count_bound_1
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end polynomial_fiber_condition

open polynomial_fiber_condition in
theorem polynomial_fiber : polynomial_fiber_condition := by
  intro σ _ _ s s' r W
  have hsub : exists_analytic_spanning_family '' {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W} ⊆ ↑(substitution_index_data σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact encoding_mem_of_weight_bound hκ
  have hinj : Set.InjOn exists_analytic_spanning_family {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W} := analytic_section_encoding_injective.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (exists_analytic_spanning_family '' {κ : AnalyticLocalSection σ s s' r | κ.valuation_weight_bound W}).ncard ≤
        (↑(substitution_index_data σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (substitution_index_data σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ monomial_count_bound_1 (card σ + r) s' W := card_section_encodings_le W

end w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
