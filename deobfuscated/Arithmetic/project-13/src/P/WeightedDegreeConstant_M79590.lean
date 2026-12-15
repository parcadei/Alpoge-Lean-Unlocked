import P.CyclotomicEvalInjective_M90908
import P.WeightEqSumCoordinates_M72643

open MvPolynomial Finsupp
noncomputable section
namespace w_arith.MultivariatePolynomialCoefficients

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

private theorem weighted_degree_add_2 {p q : MvPolynomial φ S} {y : ℕ} (hp : all_support_weights_le u p y)
    (hq : all_support_weights_le u q y) :
    all_support_weights_le u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

private theorem weighted_degree_mul {p q : MvPolynomial φ S} {y y' : ℕ} (hp : all_support_weights_le u p y)
    (hq : all_support_weights_le u q y') :
    all_support_weights_le u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

private theorem weighted_degree_mono {p : MvPolynomial φ S} {y y' : ℕ} (hp : all_support_weights_le u p y) (h : y ≤ y') :
    all_support_weights_le u p y' :=
  fun b hb => (hp b hb).trans h

private theorem weighted_degree_constant (c : S) : all_support_weights_le u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem weighted_degree_pow {p : MvPolynomial φ S} {y : ℕ} (hp : all_support_weights_le u p y) (n : ℕ) :
    all_support_weights_le u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using weighted_degree_constant u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using weighted_degree_mul u ih hp

private theorem binary_variable_weighted_degree (v : φ) : all_support_weights_le u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem weighted_degree_linear_combination {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, all_support_weights_le u (p i) y) : all_support_weights_le u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weighted_degree_add_2 u (hp i (Finset.mem_insert_self _ _))
        (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem weighted_degree_pow_sub_pow (v : φ) (wed_100 : 0 < u v) {q : MvPolynomial φ S}
    (hq : all_support_weights_le u (q - X v) (u v - 1)) (a : ℕ) : all_support_weights_le u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
  refine weighted_degree_linear_combination u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := weighted_degree_mul u (weighted_degree_mul u (weighted_degree_pow u hq (m + 1))
      (weighted_degree_pow u (binary_variable_weighted_degree u v) (m + 1 + k - (m + 1))))
    (by simpa using weighted_degree_constant u ((m + 1 + k).choose (m + 1) : S))
  refine weighted_degree_mono u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem sup_power_filtration_bound (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have h_le_1198 : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have spe_100 : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (h_le_1198 ht)))
    have finite_prime_condition_of_max_valuation_diff : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right spe_100))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right finite_prime_condition_of_max_valuation_diff))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

private def lift_polynomial_coefficients_1 (h_loc_14616 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp h_loc_14616

private def extend_polynomial_hom (h_loc_14616 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (lift_polynomial_coefficients_1 h_loc_14616) (C Polynomial.X) fun _ => Commute.all _ _

private def lift_polynomial_coefficients (h_loc_14616 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((lift_polynomial_coefficients_1 h_loc_14616).restrictScalars K).toLinearMap

private def extended_polynomial_span (h_loc_14616 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))
    (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (lift_polynomial_coefficients h_loc_14616) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (h_loc_14616 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

private theorem lift_polynomial_coefficients_apply (q : MvPolynomial φ L) : lift_polynomial_coefficients_1 h_loc_14616 q =
    MvPolynomial.map Polynomial.C (h_loc_14616 q) := rfl

private theorem extend_hom_const (q : MvPolynomial φ L) : extend_polynomial_hom h_loc_14616 (Polynomial.C q) =
    lift_polynomial_coefficients_1 h_loc_14616 q := by
  simp [extend_polynomial_hom]

private theorem extend_polynomial_monomial_one (q : MvPolynomial φ L) :
    extend_polynomial_hom h_loc_14616 (Polynomial.monomial 1 q) = C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 q := by
  simp [extend_polynomial_hom, mul_comm]

private theorem mul_lift_mem_extended_span {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 q ∈ extended_polynomial_span h_loc_14616 U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

private theorem extended_span_fg {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (extended_polynomial_span h_loc_14616 U).FG := by
  obtain ⟨S, hS⟩ := hU.map (lift_polynomial_coefficients h_loc_14616)
  refine ⟨S, ?_⟩
  rw [extended_polynomial_span, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

private theorem exists_extension_relation_of_span_top {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ weighted_polynomial_submodule_transform w g
        (extended_polynomial_span h_loc_14616 U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, all_support_weights_le w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 q ∈ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (weighted_transform_mono _ _ _ (Nat.le_add_right _ _) hy)
          (weighted_transform_mono _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (h_loc_14616 c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 (c • q) =
            lift_polynomial_coefficients_1 h_loc_14616 c * (C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact weighted_transform_supermultiplicative _ _ _ _ _
            (Submodule.mul_mem_mul (map_const_mem_weighted_transform _ _ _ hy') hy) }
  have h_le_1487 : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, le_weighted_transform _ _ _ (mul_lift_mem_extended_span h_loc_14616 hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := h_le_1487 (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (h_loc_14616 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem lift_variable_power_expansion (v : φ) : extend_polynomial_hom h_loc_14616 (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (h_loc_14616 (X v) ^ a v - X v ^ a v) := by
  rw [extend_hom_const, lift_polynomial_coefficients_apply]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

private theorem weighted_extension_leading_term (height_bound_scaled_monomial : ∀ v, a v * w v = g)
    (hlead : ∀ v, all_support_weights_le w (h_loc_14616 (X v) - X v) (w v - 1)) :
    weighted_polynomial_extension U a ≤ ((weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U) g).restrictScalars K).comap
        ((extend_polynomial_hom h_loc_14616).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [extend_hom_const, lift_polynomial_coefficients_apply, map_pow]
    refine map_const_mem_weighted_transform _ _ _ ?_
    have hw : all_support_weights_le w (h_loc_14616 (X v)) (w v) := by
      have := weighted_degree_add_2 w (weighted_degree_mono _ (hlead v) (Nat.sub_le _ _)) (binary_variable_weighted_degree w v)
      simpa using this
    have := weighted_degree_pow w hw (a v)
    rwa [height_bound_scaled_monomial v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [extend_polynomial_monomial_one]
    exact le_weighted_transform _ _ _ (mul_lift_mem_extended_span h_loc_14616 hx)

private theorem pow_le_weighted_transform_rank (height_bound_scaled_monomial : ∀ v, a v * w v = g)
    (hlead : ∀ v, all_support_weights_le w (h_loc_14616 (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U) (n * g)).restrictScalars L).comap
          (extend_polynomial_hom h_loc_14616).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_one, zero_mul]
    simpa using map_const_mem_weighted_transform w g (extended_polynomial_span h_loc_14616 U) (weighted_degree_constant w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : extend_polynomial_hom h_loc_14616 y ∈ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U) g :=
      (Submodule.span_le (p := ((weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U) g).restrictScalars L).comap
          (extend_polynomial_hom h_loc_14616).toLinearMap)).2
        (fun z hz => by
          have := weighted_extension_leading_term h_loc_14616 w g a height_bound_scaled_monomial hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
              AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_mul]
    rw [add_mul, one_mul]
    exact weighted_transform_supermultiplicative _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (h_loc_14616 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem weighted_degree_power_difference (hg : 0 < g) (height_bound_scaled_monomial : ∀ v, a v * w v = g)
    (hlead : ∀ v, all_support_weights_le w (h_loc_14616 (X v) - X v) (w v - 1)) (v : φ) :
    all_support_weights_le w (h_loc_14616 (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by
    have := height_bound_scaled_monomial v; rw [h, mul_zero] at this; omega
  have := weighted_degree_pow_sub_pow w v hw (hlead v) (a v)
  rwa [height_bound_scaled_monomial v] at this

private theorem weighted_span_degree_bound (hg : 0 < g) (height_bound_scaled_monomial : ∀ v, a v * w v = g)
    (hlead : ∀ v, all_support_weights_le w (h_loc_14616 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 f₀ ∈ I)
    (h_loc_17819 : ∀ v, X v ^ a v + C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 (h v) ∈ I) :
    Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U)
          ((s + 1) * g - 1)).restrictScalars L).comap
        (extend_polynomial_hom h_loc_14616).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U)
          (g - 1)).restrictScalars L).comap (extend_polynomial_hom h_loc_14616).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [extend_polynomial_monomial_one]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [map_add, lift_variable_power_expansion, extend_polynomial_monomial_one]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (h_loc_14616 (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 (h v) = (X v ^ a v + C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 (h v)) +
          MvPolynomial.map Polynomial.C (h_loc_14616 (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (h_loc_17819 v)
        (map_const_mem_weighted_transform _ _ _ (weighted_degree_power_difference h_loc_14616 w g a hg height_bound_scaled_monomial hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := pow_le_weighted_transform_rank h_loc_14616 w g a height_bound_scaled_monomial hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, h_loc_7060⟩ := Submodule.mem_sup.1 hx'
    rw [← h_loc_7060, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine weighted_transform_mono _ _ _ ?_
        (weighted_transform_supermultiplicative _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := pow_le_weighted_transform_rank h_loc_14616 w g a height_bound_scaled_monomial hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (weighted_transform_mono _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

private theorem weighted_span_elimination (hg : 0 < g) (height_bound_scaled_monomial : ∀ v, a v * w v = g)
    (hlead : ∀ v, all_support_weights_le w (h_loc_14616 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 f₀ ∈ I)
    (h_loc_17819 : ∀ v, X v ^ a v + C Polynomial.X * lift_polynomial_coefficients_1 h_loc_14616 (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v =>
        (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ extended_polynomial_span h_loc_14616 U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U)
          ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
      Submodule.span _
    ((Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L)))).map
        (extend_polynomial_hom h_loc_14616).toLinearMap : Set _)
  have h_loc_11827 : ∀ y ∈ Submodule.span L (weighted_polynomial_extension U a : Set (Polynomial (MvPolynomial φ L))),
      extend_polynomial_hom h_loc_14616 y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have h_loc_7910 : ∀ n, T ^ n ≤ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact pow_le_weighted_transform_rank h_loc_14616 w g a height_bound_scaled_monomial hlead n hy
  have pol_110 : Submodule.span (MvPolynomial φ L) (Set.range fun v =>
      (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ extended_polynomial_span h_loc_14616 U ≤
      T ⊔ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) =
          extend_polynomial_hom h_loc_14616 (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (h_loc_14616 (X v) ^ a v - X v ^ a v) := by
        rw [lift_variable_power_expansion]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (h_loc_11827 _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (map_const_mem_weighted_transform _ _ _ (weighted_degree_power_difference h_loc_14616 w g a hg height_bound_scaled_monomial hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : lift_polynomial_coefficients (K := K) h_loc_14616 q = extend_polynomial_hom h_loc_14616 (Polynomial.monomial 1 q) := by
        rw [extend_polynomial_monomial_one]; rfl
      rw [e]
      exact h_loc_11827 _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have combined_bound_eq : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U)
      ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact weighted_span_degree_bound h_loc_14616 w g a hg height_bound_scaled_monomial hlead f₀ h s hs I hI0 h_loc_17819 hy
  calc _ ≤ (T ⊔ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U) (g - 1)) ^ (s + 1) := pow_le_pow_left' pol_110 _
    _ ≤ T ^ (s + 1) ⊔ weighted_polynomial_submodule_transform w g (extended_polynomial_span h_loc_14616 U) ((s + 1) * g - 1) :=
      sup_power_filtration_bound T _ g hg (weighted_transform_supermultiplicative _ _ _) (weighted_transform_mono _ _ _) h_loc_7910 s
    _ ≤ _ := sup_le combined_bound_eq le_sup_right

end Power

theorem weighted_polynomial_statement : polynomial_separation_condition := by
  intro h_linIndep_45 hnorm σ φ K _ _ _ _ w f τ U a γ g h_finite_24
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) h_finite_24.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := h_finite_24.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := exists_generators_of_mem_variable_powers (K := K)
      (L := relative_polynomial f K) h_linIndep_45 hnorm
    (U.map (cyclotomic_eval_hom f).toLinearMap) (h_finite_24.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh h_le_7198 using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs h_le_7198
  have hlift : ∀ Q, relative_coefficient_hom f (exists_uniform_model_threshold τ Q) =
      C Polynomial.X * lift_polynomial_coefficients_1 (lift_relative_polynomial_hom f τ) (cyclotomic_eval_hom f Q) := by
    intro Q
    rw [lift_polynomial_coefficients_apply, lift_relative_polynomial_apply f τ h_finite_24.shift.base]
    simp only [relative_coefficient_hom, exists_uniform_model_threshold, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom,
        Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (cyclotomic_eval_hom f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (cyclotomic_eval_hom f (K := K)).toRingHom from RingHom.ext fun x =>
            Polynomial.map_C _]
  have hlead : ∀ v, all_support_weights_le (w ∘ f) (lift_relative_polynomial_hom f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : lift_relative_polynomial_hom f τ (X v) - X v =
        MvPolynomial.map (cyclotomic_eval_hom f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [lift_relative_polynomial_hom, map_sub]
    rw [h1] at hβ
    have := h_finite_24.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have hlo_136 : Ideal.span ((U.map (cyclotomic_eval_hom f).toLinearMap :
      Submodule K (MvPolynomial φ (relative_polynomial f K))) :
      Set (MvPolynomial φ (relative_polynomial f K))) = ⊤ := by
    obtain ⟨R, hR, hlo_118, hRs⟩ := h_finite_24.perturbed_intersection_bound
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (is_unit_eval_of_supported_compl f hlo_118 hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (exists_uniform_model_threshold τ f₀) (Set.range fun v => X v ^ a v + exists_uniform_model_threshold τ (h v))
  have hI0 : C Polynomial.X * lift_polynomial_coefficients_1 (lift_relative_polynomial_hom f τ) (cyclotomic_eval_hom f f₀) ∈ Ideal.span
      (relative_coefficient_hom f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have h_loc_17819 : ∀ v, X v ^ a v + C Polynomial.X * lift_polynomial_coefficients_1 (lift_relative_polynomial_hom f τ) (h₁ v) ∈ Ideal.span
      (relative_coefficient_hom f '' G) := by
    intro v
    rw [← h_le_7198 v, ← hlift]
    have e : relative_coefficient_hom f (X v ^ a v + exists_uniform_model_threshold τ (h v)) =
        X v ^ a v + relative_coefficient_hom f (exists_uniform_model_threshold τ (h v)) := by
      simp [relative_coefficient_hom]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := weighted_generator_power_bound (w ∘ f) g _ a s _ hg h_finite_24.box
    (extended_span_fg (lift_relative_polynomial_hom f τ) (h_finite_24.fg.map _))
    (weighted_span_elimination (lift_relative_polynomial_hom f τ) (w ∘ f) g a hg h_finite_24.box hlead _ h₁ s hs _ hI0 h_loc_17819)
    (exists_extension_relation_of_span_top (lift_relative_polynomial_hom f τ) (w ∘ f) g hlo_136)
  obtain ⟨M, first_period_eq, hMs, hMI⟩ := monic_relation_descent f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, first_period_eq, hMs, hMI⟩

end w_arith.MultivariatePolynomialCoefficients
