module
public import Q.OneMatrixAction_M97701
public import Q.NormKroneckerEqMul_M56470
public import Q.CoeffOneEqMulWittCoordinate_M90070

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace ArithmeticPolynomialData

theorem witt_map_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp

theorem witt_map_eq_self {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem shift_coeff_zero (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0 : MvPolynomial (V n) k)).restrictScalars k
  have h := map_coordinate_eval φ (fun i' => WittVector.map Polynomial.C (exists_universal_support_polynomial p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (exists_universal_support_polynomial p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = exists_universal_support_polynomial p k := by
    funext i'
    rw [map_add, witt_map_map, witt_map_eq_self]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, eval_elimination_coordinate] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end ArithmeticPolynomialData

theorem constant_coeff_translation (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ : MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : V n => (0 : k))
  have h := map_coordinate_eval ψ (fun i => algebraic_relation_of_cofinite_specializations p k _ (z i) + exists_universal_support_polynomial p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (V n) k →+* k)
      (algebraic_relation_of_cofinite_specializations p k _ (z i) + exists_universal_support_polynomial p k i)) = z := by
    funext i
    rw [map_add, specialization_relation_congr]
    have : WittVector.map (ψ : MvPolynomial (V n) k →+* k) (exists_universal_support_polynomial p k i) = 0 := by
      ext j; simp [exists_universal_support_polynomial, ψ]
    rw [this, add_zero]
    exact ArithmeticPolynomialData.witt_map_eq_self _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem shift_translation_compatible (z : Fin n → WittVector p k) : Pai_100 (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, map_coordinate_eval]
    conv_rhs => rw [trans, map_coordinate_eval]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (exists_universal_support_polynomial p k i')) =
        WittVector.map Polynomial.C (algebraic_relation_of_cofinite_specializations p k _ (z i') + exists_universal_support_polynomial p k i') := by
      rw [ArithmeticPolynomialData.witt_map_map, ← map_universal_witt_polynomial_1 (k := k) (fun i => algebraic_relation_of_cofinite_specializations p k _ (z i) + exists_universal_support_polynomial p k i) i',
        ArithmeticPolynomialData.witt_map_map]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (exists_universal_support_polynomial p k i') =
        WittVector.map Polynomial.C (exists_universal_support_polynomial p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, map_universal_witt_polynomial_1]
    have h3 : WittVector.map Polynomial.C (algebraic_relation_of_cofinite_specializations p k (MvPolynomial (V n) k) (z i')) =
        algebraic_relation_of_cofinite_specializations p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [algebraic_relation_of_cofinite_specializations, algebraic_relation_of_cofinite_specializations, ArithmeticPolynomialData.witt_map_map]; congr 1
    rw [map_add, map_add, h1, specialization_relation_congr, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem translation_indicator_decomposition (z : Fin n → WittVector p k) : IndicatorDecomposition polynomial_vector_degree (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : V n | polynomial_vector_degree u < polynomial_vector_degree ((i, j) : V n)}).toSubring
  have hlt : ∀ l < j, polynomial_vector_degree ((i, l) : V n) < polynomial_vector_degree ((i, j) : V n) := by
    intro l hl; have := i.isLt; simp only [polynomial_vector_degree]; nlinarith
  have hc : ∀ l, (algebraic_relation_of_cofinite_specializations p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [algebraic_relation_of_cofinite_specializations, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (exists_universal_support_polynomial p k i).coeff l ∈ A := fun l hl => by
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have h_loc_3012 := compare_sections_of_orbit_bounds A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : V n)) = (algebraic_relation_of_cofinite_specializations p k _ (z i) + exists_universal_support_polynomial p k i).coeff j := by
    simp [trans, ev_variable]
  rw [e]
  have hX : (exists_universal_support_polynomial p k i).coeff j = X (i, j) := by simp [exists_universal_support_polynomial]
  have e2 : (algebraic_relation_of_cofinite_specializations p k _ (z i) + exists_universal_support_polynomial p k i).coeff j - X (i, j) =
      ((algebraic_relation_of_cofinite_specializations p k _ (z i) + exists_universal_support_polynomial p k i).coeff j - (algebraic_relation_of_cofinite_specializations p k _ (z i)).coeff j - (exists_universal_support_polynomial p k i).coeff j) +
        (algebraic_relation_of_cofinite_specializations p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem h_loc_3012 (hc j)

namespace ArithmeticPolynomialData

theorem witt_shift_variable (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (exists_universal_support_polynomial p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, ev_variable]

theorem universal_witt_coeff_1 (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (exists_universal_support_polynomial p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [exists_universal_support_polynomial]

theorem teichmuller_coeff_supported (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem ultrametric_theta_torsion_criterion (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | polynomial_vector_degree u ≤ polynomial_vector_degree v} := by
  obtain ⟨i', j⟩ := v
  rw [witt_shift_variable]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (V n) := {u | polynomial_vector_degree u < polynomial_vector_degree ((i', j) : V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have h_mem_290 : ∀ G : (MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have h_mem_369 : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, polynomial_vector_degree ((i', l) : V n) < polynomial_vector_degree ((i', j) : V n) := by
      intro l hl; have := i'.isLt; simp only [polynomial_vector_degree]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (exists_universal_support_polynomial p k i')).coeff l ∈ B := by
      intro l hl; apply h_mem_290; intro a
      rw [universal_witt_coeff_1, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => h_mem_290 _ fun a => teichmuller_coeff_supported s l a
    have h_loc_3012 := h_mem_369 _ (compare_sections_of_orbit_bounds B j ha hb) a
    have hmono : supported k s ≤ supported k {u | polynomial_vector_degree u ≤ polynomial_vector_degree ((i', j) : V n)} :=
      supported_mono fun u (hu : polynomial_vector_degree u < _) => show polynomial_vector_degree u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (exists_universal_support_polynomial p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using h_loc_3012)) ?_)
      (teichmuller_coeff_supported _ j a)
    rw [universal_witt_coeff_1, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show polynomial_vector_degree _ ≤ polynomial_vector_degree _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, universal_witt_coeff_1, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show polynomial_vector_degree _ ≤ polynomial_vector_degree _ from le_rfl), Subalgebra.zero_mem _]

end ArithmeticPolynomialData

namespace ArithmeticPolynomialData

def weighted_coeff_filtration (σ : Type*) (w : σ → ℕ) : Mri_100 (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [PolynomialRelations_4.eq_zero_of_mem_constant_support hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, noe_100, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using noe_100
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem mem_weighted_piece_iff {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (weighted_coeff_filtration σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl

theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (vector_weight_1 p) c + a = vector_weight_1 p v := by
  let Φ := weighted_coeff_filtration (k := k) (V n) (vector_weight_1 p)
  have hx : witt_coefficient_condition Φ 1 v.2 (WittVector.map Polynomial.C (exists_universal_support_polynomial p k v.1)) := by
    intro j _
    rw [universal_witt_coeff_1, mem_weighted_piece_iff]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [PolynomialRelations_4.support_variable_eq_single hc, PolynomialRelations_4.weight_single_one_1]; simp [vector_weight_1]
    · simp at hc
  have hy : witt_coefficient_condition Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply witt_coefficient_condition.witt_weight_bound_teichmuller
      rw [mem_weighted_piece_iff]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [PolynomialRelations_4.eq_zero_of_mem_constant_support hc]; simp
      · simp at hc
    · exact witt_coefficient_condition.exists_bounded_local_ideal_expansion
  have := (hx.add hy) v.2 le_rfl
  rw [← witt_shift_variable, mem_weighted_piece_iff] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

def aev_100 (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [shift_coeff_zero, smul_eq_mul]
    ring

theorem deriv_eq_auxiliary_transform (i : Fin n) (P : MvPolynomial (V n) k) :
    aev_100 (p := p) i P = (shift p k i P).coeff 1 := rfl

end ArithmeticPolynomialData

theorem vector_weight_scaling [CharP k p] [PerfectRing k p] :
    MatrixNormScaling (vector_weight_1 p) (polynomial_vector_degree (n := n)) (fun i => shift p k i) where
  weight_pos_1 v := pow_pos (Fact.out : p.Prime).pos _
  index_eq_of_minor_eq := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a * n + i = b * n + j at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : a = b := by
      have : (a * n + i) / n = (b * n + j) / n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := ArithmeticPolynomialData.shift_coeff_zero i P
  hom i v a := ArithmeticPolynomialData.hom i v a
  supp i v a := ArithmeticPolynomialData.ultrametric_theta_torsion_criterion i v a
  ker F hF := by
    by_contra szp_100
    push Not at szp_100
    apply not_irreducible_of_pderiv_zero (p := p) _ hF
    rintro ⟨i, j⟩
    refine derivation_coordinate_recurrence i (ArithmeticPolynomialData.aev_100 (p := p) i) ?_ ?_ ?_ (szp_100 i) j
    · intro v wed_100
      rw [ArithmeticPolynomialData.deriv_eq_auxiliary_transform, ArithmeticPolynomialData.witt_shift_variable]
      simp [wed_100]
    · rw [ArithmeticPolynomialData.deriv_eq_auxiliary_transform, ArithmeticPolynomialData.witt_shift_variable]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := witt_add_linear_coeff_zero (exists_universal_support_polynomial p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ArithmeticPolynomialData.deriv_eq_auxiliary_transform, ArithmeticPolynomialData.witt_shift_variable]
      simp [exists_universal_support_polynomial]

end MultivariatePolynomial_2
