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
  ext j; simp [WittVector.map_coeff]
theorem witt_map_eq_self {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [WittVector.map_coeff, hf]
theorem shift_coeff_zero (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    show ((shift p k i) (algebraMap k _ c)).coeff 0 = algebraMap k _ c
    rw [AlgHom.commutes, Polynomial.algebraMap_apply, Polynomial.coeff_C_zero]
  | add P Q hP hQ => rw [map_add, Polynomial.coeff_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, Polynomial.mul_coeff_zero, hP]
    congr 1
    rw [show shift p k i (X v) = _ from ev_variable _ v]
    split_ifs
    · rw [Polynomial.coeff_zero_eq_eval_zero, PolynomialFamily_1.witt_add_teichmuller_eval_zero]; simp [exists_universal_support_polynomial]
    · simp [exists_universal_support_polynomial, WittVector.map_coeff]
end ArithmeticPolynomialData

theorem constant_coeff_translation (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  have hu : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (exists_universal_support_polynomial p k i) = 0 := by
    intro i; ext j; simp [exists_universal_support_polynomial, WittVector.map_coeff]
  have hc : ∀ i, WittVector.map (constantCoeff : MvPolynomial (V n) k →+* k)
      (algebraic_relation_of_cofinite_specializations p k (MvPolynomial (V n) k) (z i)) = z i := by
    intro i
    rw [MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, ArithmeticPolynomialData.witt_map_map]
    exact ArithmeticPolynomialData.witt_map_eq_self _ (fun x => by simp) _
  have key : (constantCoeff : MvPolynomial (V n) k →+* k).comp
      (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) =
      (ev k z : MvPolynomial (V n) k →+* k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show constantCoeff (trans z (C c)) = ev k z (C c)
      simp [MvPolynomial.algHom_C]
    · intro v
      show constantCoeff (trans z (X v)) = ev k z (X v)
      simp only [MultivariatePolynomial_2.trans, ev_variable]
      rw [← WittVector.map_coeff (constantCoeff : MvPolynomial (V n) k →+* k), map_add, hu, hc,
        add_zero]
  exact DFunLike.congr_fun key P
theorem shift_translation_compatible (z : Fin n → WittVector p k) : Pai_100 (fun i => shift p k i) (trans z) := by
  intro i P a
  show trans z ((shift p k i P).coeff a) = (shift p k i (trans z P)).coeff a
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i', WittVector.map
      ((Polynomial.mapAlgHom (trans z) :
          (MvPolynomial (V n) k)[X] →ₐ[k] (MvPolynomial (V n) k)[X]) :
        (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
      (WittVector.map Polynomial.C (exists_universal_support_polynomial p k i') +
        if i' = i then WittVector.teichmuller p Polynomial.X else 0) =
      WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (algebraic_relation_of_cofinite_specializations p k _ (z i') + exists_universal_support_polynomial p k i') := by
    intro i'
    have h1 : ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X]).comp
        Polynomial.C =
        Polynomial.C.comp (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k) :=
      RingHom.ext fun x => by simp [Polynomial.coe_mapAlgHom]
    have h2 : (Polynomial.C : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X]).comp
        (algebraMap k (MvPolynomial (V n) k)) = algebraMap k (MvPolynomial (V n) k)[X] :=
      RingHom.ext fun c => (Polynomial.algebraMap_apply c).symm
    have hT : WittVector.map (trans z : MvPolynomial (V n) k →+* MvPolynomial (V n) k)
        (exists_universal_support_polynomial p k i') = algebraic_relation_of_cofinite_specializations p k _ (z i') + exists_universal_support_polynomial p k i' := map_universal_witt_polynomial_1 _ i'
    have hS : WittVector.map (shift p k i : MvPolynomial (V n) k →+* (MvPolynomial (V n) k)[X])
        (exists_universal_support_polynomial p k i') = WittVector.map Polynomial.C (exists_universal_support_polynomial p k i') +
          (if i' = i then WittVector.teichmuller p Polynomial.X else 0) := map_universal_witt_polynomial_1 _ i'
    have hd : WittVector.map ((Polynomial.mapAlgHom (trans z) : (MvPolynomial (V n) k)[X] →ₐ[k]
        (MvPolynomial (V n) k)[X]) : (MvPolynomial (V n) k)[X] →+* (MvPolynomial (V n) k)[X])
        (if i' = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
          else 0) =
        if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      split_ifs
      · rw [WittVector.map_teichmuller]; simp [Polynomial.coe_mapAlgHom]
      · exact map_zero _
    rw [map_add, map_add, specialization_relation_congr, hS, hd, ArithmeticPolynomialData.witt_map_map, h1, ← ArithmeticPolynomialData.witt_map_map, hT, map_add,
      MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, ArithmeticPolynomialData.witt_map_map, h2, add_assoc]
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    unfold MultivariatePolynomial_2.shift MultivariatePolynomial_2.trans
    rw [map_coordinate_eval, map_coordinate_eval]
    exact congrArg (fun Z => ev k Z P) (funext exists_ad_nilpotent_eigenvector_of_row_pairings)
  rw [← key, Polynomial.coe_mapAlgHom, Polynomial.coeff_map]
  rfl
theorem translation_indicator_decomposition (z : Fin n → WittVector p k) : IndicatorDecomposition polynomial_vector_degree (trans z) := by
  rintro ⟨i, j⟩
  have hc : ∀ l, (algebraic_relation_of_cofinite_specializations p k (MvPolynomial (V n) k) (z i)).coeff l ∈
      supported k {u : V n | polynomial_vector_degree u < polynomial_vector_degree (i, j)} := by
    intro l; rw [MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (exists_universal_support_polynomial p k i).coeff l ∈ supported k {u : V n | polynomial_vector_degree u < polynomial_vector_degree (i, j)} := by
    intro l hl
    simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
    apply X_mem_supported.2
    show polynomial_vector_degree (i, l) < polynomial_vector_degree (i, j)
    have := i.pos
    simp only [polynomial_vector_degree]; nlinarith
  have key := compare_sections_of_orbit_bounds (supported k {u : V n | polynomial_vector_degree u < polynomial_vector_degree (i, j)}).toSubring j
    (fun l _ => hc l) hu
  have h := add_mem key (hc j)
  rw [sub_right_comm, sub_add_cancel] at h
  simpa [MultivariatePolynomial_2.trans, ev_variable, exists_universal_support_polynomial] using h
namespace ArithmeticPolynomialData

theorem witt_shift_variable (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (exists_universal_support_polynomial p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  exact ev_variable _ v
theorem universal_witt_coeff_1 (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (exists_universal_support_polynomial p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [exists_universal_support_polynomial, WittVector.map_coeff]
theorem teichmuller_coeff_supported (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp
private theorem mem_map_range_iff_coeff_supported {s : Set (V n)} {f : (MvPolynomial (V n) k)[X]} :
    f ∈ (Polynomial.mapRingHom (supported k s).toSubring.subtype).range ↔
      ∀ a, f.coeff a ∈ supported k s := by
  constructor
  · rintro ⟨g, rfl⟩ a
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (g.coeff a).2
  · intro h
    obtain ⟨g, hg⟩ := (Polynomial.lifts_iff_coeff_lifts (f := (supported k s).toSubring.subtype)
      f).2 fun a => ⟨⟨_, h a⟩, rfl⟩
    exact ⟨g, hg⟩
theorem ultrametric_theta_torsion_criterion (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | polynomial_vector_degree u ≤ polynomial_vector_degree v} := by
  have hx : ∀ l ≤ v.2, (WittVector.map Polynomial.C (exists_universal_support_polynomial p k v.1)).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | polynomial_vector_degree u ≤ polynomial_vector_degree v}).toSubring.subtype).range := by
    intro l hl
    rw [mem_map_range_iff_coeff_supported, universal_witt_coeff_1]
    intro b
    rw [Polynomial.coeff_C]
    split_ifs
    · apply X_mem_supported.2
      show polynomial_vector_degree (v.1, l) ≤ polynomial_vector_degree v
      simp only [polynomial_vector_degree]; gcongr
    · exact zero_mem _
  have hy : ∀ l, (if v.1 = i then
      WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0).coeff l ∈
      (Polynomial.mapRingHom (supported k {u : V n | polynomial_vector_degree u ≤ polynomial_vector_degree v}).toSubring.subtype).range := by
    intro l; rw [mem_map_range_iff_coeff_supported]; intro b
    split_ifs
    · exact teichmuller_coeff_supported _ l b
    · simp
  have h := add_mem (compare_sections_of_orbit_bounds _ v.2 (fun l hl => hx l hl.le) (fun l _ => hy l))
    (add_mem (hx v.2 le_rfl) (hy v.2))
  rw [sub_sub, sub_add_cancel] at h
  rw [witt_shift_variable]
  exact mem_map_range_iff_coeff_supported.1 h a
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
  intro c hc
  have hW : witt_coefficient_condition (weighted_coeff_filtration (k := k) (V n) (vector_weight_1 p)) 1 v.2
      (WittVector.map Polynomial.C (exists_universal_support_polynomial p k v.1) +
        if v.1 = i then WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
        else 0) := by
    refine witt_coefficient_condition.add ?_ ?_
    · intro j _
      rw [universal_witt_coeff_1, mem_weighted_piece_iff]
      intro b c' hc'
      rw [Polynomial.coeff_C] at hc'
      split_ifs at hc' with hb
      · rw [PolynomialRelations_4.support_variable_eq_single hc', PolynomialRelations_4.weight_single_one_1, hb]; simp [vector_weight_1]
      · simp at hc'
    · split_ifs
      · refine witt_coefficient_condition.witt_weight_bound_teichmuller ?_
        rw [mem_weighted_piece_iff]; intro b c' hc'
        rw [Polynomial.coeff_X] at hc'
        split_ifs at hc' with hb
        · rw [← C_1] at hc'; rw [PolynomialRelations_4.eq_zero_of_mem_constant_support hc', ← hb]; simp
        · simp at hc'
      · exact witt_coefficient_condition.exists_bounded_local_ideal_expansion
  have h := mem_weighted_piece_iff.1 (hW v.2 le_rfl) a c (by rw [witt_shift_variable] at hc; exact hc)
  have h' : ((Finsupp.weight (vector_weight_1 p) c + a : ℕ) : ℤ) = ((vector_weight_1 p v : ℕ) : ℤ) := by
    rw [h]; simp [vector_weight_1]
  exact_mod_cast h'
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
    MatrixNormScaling (vector_weight_1 p) (polynomial_vector_degree (n := n)) (fun i => shift p k i) := by
  refine ⟨fun v => pow_pos (Fact.out : Nat.Prime p).pos _, ?_,
    ArithmeticPolynomialData.shift_coeff_zero,
    ArithmeticPolynomialData.hom, ArithmeticPolynomialData.ultrametric_theta_torsion_criterion, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [polynomial_vector_degree] at h
    have ha := a.isLt
    have hc := c.isLt
    have noe_100 : b = d := by
      rcases lt_trichotomy b d with noe_100 | noe_100 | noe_100
      · exfalso; have : (b + 1) * n ≤ d * n := Nat.mul_le_mul_right _ noe_100; nlinarith
      · exact noe_100
      · exfalso; have : (d + 1) * n ≤ b * n := Nat.mul_le_mul_right _ noe_100; nlinarith
    subst noe_100
    exact Prod.ext (Fin.ext (Nat.add_left_cancel h)) rfl
  · intro F hF
    by_contra szp_100
    push_neg at szp_100
    refine not_irreducible_of_pderiv_zero (p := p) (fun v => ?_) hF
    refine derivation_coordinate_recurrence v.1 (ArithmeticPolynomialData.aev_100 (p := p) v.1) ?_ ?_ ?_
      (by rw [ArithmeticPolynomialData.deriv_eq_auxiliary_transform]; exact szp_100 v.1) v.2
    · intro u hu
      simp [ArithmeticPolynomialData.deriv_eq_auxiliary_transform, ArithmeticPolynomialData.witt_shift_variable, hu, ArithmeticPolynomialData.universal_witt_coeff_1]
    · simp [ArithmeticPolynomialData.deriv_eq_auxiliary_transform, ArithmeticPolynomialData.witt_shift_variable, ArithmeticPolynomialData.universal_witt_coeff_1,
        WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero]
    · intro j hj
      have := witt_add_linear_coeff_zero (p := p) (exists_universal_support_polynomial p k v.1) j hj
      simpa [ArithmeticPolynomialData.deriv_eq_auxiliary_transform, ArithmeticPolynomialData.witt_shift_variable, exists_universal_support_polynomial] using this
end MultivariatePolynomial_2
