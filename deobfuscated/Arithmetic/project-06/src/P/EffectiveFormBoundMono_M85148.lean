module
public import P.HomogeneousRelationOrGradientHeightBou_M28860
import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses
open MvPolynomial AbcStatement_1 w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H)
    (hle : e ≤ e') : Bounded_1 e' H :=
  ⟨hH.1.trans hle, hH.2.trans (Nat.pow_le_pow_right two_pos hle)⟩

private theorem bounded_rename_of_le {σ τ : Type} {e : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded_1 e H)
    (f : σ → τ) : Bounded_1 e (rename f H) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ e e H H
  exact h_loc_25116 hH f

private theorem bounded_coeff_option_equiv_left {σ : Type} {e : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded_1 e R) (k : ℕ) : Bounded_1 e ((optionEquivLeft ℤ σ R).coeff k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_loc_20420, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ e e 0 0
  exact (h_loc_20420 R hR).2 k

private theorem combine_iterate_bounds {a : ℕ} {G G' : ℕ → ℕ} (hs : SiegelGeneratorStep a G G') (g : ℕ) :
    G ((g + 1) ^ 2) ≤ G' g := by
  obtain ⟨⟨hmono, h_le_3110⟩, exists_strip_exp_power⟩ := hs
  have hle : ∀ b, b ≤ G b := fun b =>
    calc b ≤ a + b + 2 := by omega
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
      _ ≤ G b := h_le_3110 b
  have hsq : (g + 1) ^ 2 ≤ G g :=
    calc (g + 1) ^ 2 ≤ (a + g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        ((by omega : 2 ≤ a + 10).trans (Nat.le_self_pow two_ne_zero _))
      _ ≤ G g := h_le_3110 g
  have h_loc_11490 : ∀ i b, b ≤ G^[i] b := by
    intro i
    induction i with
    | zero => intro b; exact le_rfl
    | succ i ih => intro b; rw [Function.iterate_succ_apply]; exact (hle b).trans (ih _)
  calc G ((g + 1) ^ 2) ≤ G (G g) := hmono hsq
    _ = G^[2] g := rfl
    _ ≤ G^[7] (G^[2] g) := h_loc_11490 7 _
    _ = G^[9] g := (Function.iterate_add_apply G 7 2 g).symm
    _ ≤ G' g := exists_strip_exp_power g

private theorem subst_rename_inr {ι : Type} (q : MvPolynomial ι ℤ) :
    subst (Empty.elim : Empty → ℚ) (rename Sum.inr q) = map (algebraMap ℤ ℚ) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; simp [subst]
  | mul_X p i hp => rw [map_mul, map_mul, ← hp]; simp [subst]

private theorem aeval_subst_empty {τ K : Type} [Field K] [CharZero K] (z : τ → K)
    (f : MvPolynomial (Empty ⊕ τ) ℤ) :
    aeval z (subst (Empty.elim : Empty → ℚ) f) = aeval (Sum.elim Empty.elim z) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl e => exact e.elim
    | inr t => simp only [subst, map_mul] at hp ⊢; rw [hp]; simp

private theorem pderiv_rename_eq_zero {σ τ : Type} {f : σ → τ} {l : τ} (hl : ∀ s, f s ≠ l)
    (p : MvPolynomial σ ℤ) : pderiv l (rename f p) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨s, -, hs⟩ := Finset.mem_image.mp (vars_rename f p h)
  exact hl s hs

private def option_to_sum_at {n M : ℕ} (b : Fin (M + 1)) : Option (Fin n) → Fin n ⊕ Fin (M + 1) :=
  fun o => o.elim (Sum.inr b) Sum.inl

private theorem coordinate_insertion_injective {n M : ℕ} (b : Fin (M + 1)) :
    Function.Injective (option_to_sum_at (n := n) b) := by
  rintro (_ | i) (_ | j) h <;> simp_all [option_to_sum_at]

private def auxiliary_substitution_1 {n M : ℕ} (R : Fin (M + 1) → MvPolynomial (Option (Fin n)) ℤ) :
    Fin n ⊕ Fin (M + 1) → MvPolynomial (Empty ⊕ (Fin n ⊕ Fin (M + 1))) ℤ :=
  Sum.elim (fun _ => 0) fun b => rename Sum.inr (rename (option_to_sum_at b) (R b))

private theorem sum_elim_comp_option_embedding {K : Type} {n M : ℕ} (x : Fin (M + 1) → K) (T : Fin n → Fin (M + 1))
    (b : Fin (M + 1)) :
    Sum.elim (x ∘ T) x ∘ option_to_sum_at b = fun o : Option (Fin n) => o.elim (x b) (x ∘ T) := by
  funext o
  cases o <;> rfl

private theorem aeval_coordinate_relations {K : Type} [Field K] [CharZero K] {n M : ℕ} (x : Fin (M + 1) → K)
    (T : Fin n → Fin (M + 1)) (R : Fin (M + 1) → MvPolynomial (Option (Fin n)) ℤ)
    (hlo_118 : ∀ b, aeval (fun o : Option (Fin n) => o.elim (x b) (x ∘ T)) (R b) = 0)
    (hR1 : ∀ b, aeval (fun o : Option (Fin n) => o.elim (x b) (x ∘ T)) (pderiv none (R b)) ≠ 0) :
    polynomial_coordinate_family_condition (Finset.univ.map Function.Embedding.inl)
      (fun i => subst (Empty.elim : Empty → ℚ) (auxiliary_substitution_1 R i)) (Sum.elim (x ∘ T) x) := by
  have combine_arithmetic_bounds : ∀ j : Fin n, (Sum.inl j : Fin n ⊕ Fin (M + 1)) ∈
      Finset.univ.map Function.Embedding.inl :=
    fun j => Finset.mem_map_of_mem _ (Finset.mem_univ j)
  have hout : ∀ b : Fin (M + 1), (Sum.inr b : Fin n ⊕ Fin (M + 1)) ∉
      Finset.univ.map Function.Embedding.inl := by
    intro b hb
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hb
    simp at hj
  refine ⟨fun i hi => ?_, fun v wed_100 hsum => ?_⟩
  · cases i with
    | inl j => exact absurd (combine_arithmetic_bounds j) hi
    | inr b =>
      simp only [auxiliary_substitution_1, Sum.elim_inr, subst_rename_inr, aeval_map_algebraMap, aeval_rename,
        sum_elim_comp_option_embedding]
      exact hlo_118 b
  · funext l
    cases l with
    | inl j => exact wed_100 _ (combine_arithmetic_bounds j)
    | inr b =>
      have hb := hsum (Sum.inr b) (hout b)
      simp only [auxiliary_substitution_1, Sum.elim_inr, subst_rename_inr, pderiv_map, aeval_map_algebraMap] at hb
      rw [Finset.sum_eq_single (Sum.inr b)] at hb
      · have e : pderiv (Sum.inr b) (rename (option_to_sum_at b) (R b)) =
            rename (option_to_sum_at b) (pderiv none (R b)) :=
          pderiv_rename (coordinate_insertion_injective b) none (R b)
        rw [e, aeval_rename, sum_elim_comp_option_embedding] at hb
        exact (mul_eq_zero.mp hb).resolve_right (hR1 b)
      · intro l _ hl
        cases l with
        | inl j => rw [wed_100 _ (combine_arithmetic_bounds j), zero_mul]
        | inr c =>
          rw [pderiv_rename_eq_zero, map_zero, mul_zero]
          rintro (_ | i) h
          · exact hl (by simp_all [option_to_sum_at])
          · simp [option_to_sum_at] at h
      · intro h
        exact absurd (Finset.mem_univ _) h

private theorem eval_two_option_equiv_left_eq_aeval_1 {σ S : Type} [CommRing S] (s : S) (t : σ → S)
    (R : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ R).eval₂ (aeval t).toRingHom s =
      aeval (fun o : Option σ => o.elim s t) R := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases i with
    | none => rw [optionEquivLeft_X_none, Polynomial.eval₂_X, aeval_X]; rfl
    | some j =>
      rw [optionEquivLeft_X_some, Polynomial.eval₂_C, aeval_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      rfl

private theorem bounded_coordinate_elimination {K F : Type} [Field K] [Field F] {n M e : ℕ}
    (x : Fin (M + 1) → K) (y : Fin (M + 1) → F) (T : Fin n → Fin (M + 1))
    (h : MvPolynomial (Fin (M + 1)) ℤ) (R : MvPolynomial (Option (Fin n)) ℤ) (hR : R ≠ 0)
    (h_loc_23339 : Bounded_1 e R) (hrel : aeval (fun o : Option (Fin n) => o.elim (aeval x h) (x ∘ T)) R = 0)
    (hhx : aeval x h ≠ 0) (hy : Specialises_1 x y) (hhy : aeval y h = 0) :
    Exceptional_1 e (y ∘ T) := by
  set Q := optionEquivLeft ℤ (Fin n) R with hQ
  have h_ne_zero_368 : Q ≠ 0 := fun h0 =>
    hR ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  set k := Q.natTrailingDegree with hk
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ k ∣ Q :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc : Q.coeff k = Q'.coeff 0 := by
    have := Polynomial.coeff_mul_X_pow Q' k 0
    rwa [zero_add, mul_comm, ← hQ'] at this
  have h_ne_zero_173 : Q.coeff k ≠ 0 := Polynomial.trailingCoeff_eq_zero.not.mpr h_ne_zero_368
  have h_loc_24104 : Bounded_1 e (Q.coeff k) := bounded_coeff_option_equiv_left h_loc_23339 k
  have hx : Q'.eval₂ (aeval (x ∘ T)).toRingHom (aeval x h) = 0 := by
    have e₁ := eval_two_option_equiv_left_eq_aeval_1 (aeval x h) (x ∘ T) R
    rw [hrel, ← hQ, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at e₁
    exact (mul_eq_zero.mp e₁).resolve_left (pow_ne_zero _ hhx)
  have hf : ∀ {S : Type} [CommRing S] (w : Fin (M + 1) → S),
      aeval w (Q'.eval₂ (rename T).toRingHom h) =
        Q'.eval₂ (aeval (w ∘ T)).toRingHom (aeval w h) := by
    intro S _ w
    have e₂ := Polynomial.hom_eval₂ Q' (rename T).toRingHom (aeval w).toRingHom h
    have e₃ : (aeval w).toRingHom.comp (rename T).toRingHom = (aeval (w ∘ T)).toRingHom :=
      RingHom.ext fun (q : MvPolynomial (Fin n) ℤ) => by simp [aeval_rename]
    rw [e₃] at e₂
    exact e₂
  have hyf := hy _ ((hf x).trans hx)
  rw [hf y, hhy, Polynomial.eval₂_at_zero] at hyf
  exact ⟨Q.coeff k, h_ne_zero_173, h_loc_24104, by rw [hc]; exact hyf⟩

private def left_index_of_image {n m : ℕ}
    (t : (Finset.univ.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin m))) : Fin n :=
  (Finset.mem_map.mp t.2).choose

private theorem inl_left_index_eq {n m : ℕ}
    (t : (Finset.univ.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin m))) :
    Sum.inl (left_index_of_image t) = t.1 :=
  (Finset.mem_map.mp t.2).choose_spec.2

private theorem height_index_specialization {a : ℕ} {G : ℕ → ℕ} (h_loc_14243 : quotient_size_bounds_deriv_and_jacobian G)
    (het : valuation_extension_polynomial_estimate a G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (ha : P.M + 1 ≤ a) (h_loc_24806 : height_index_condition g P T) {F : Type} [Field F] {y : Fin (P.M + 1) → F}
    (hy : Specialises_1 P.x y) {h : MvPolynomial (Fin (P.M + 1)) ℤ} (hh : Bounded_1 g h)
    (hhx : aeval P.x h ≠ 0) (hhy : aeval y h = 0) : Exceptional_1 (G ((g + 1) ^ 2)) (y ∘ T) := by
  choose R hRb hlo_118 hR1 using (h_loc_14243 g P T h_loc_24806).1
  have hT : Function.Injective T := h_loc_24806.2.1.injective.of_comp
  have hcard : Fintype.card (Fin P.n ⊕ Fin (P.M + 1)) ≤ 2 * a := by
    have := Fintype.card_le_of_injective T hT
    simp only [Fintype.card_sum, Fintype.card_fin] at this ⊢
    omega
  have hg : g ≤ (g + 1) ^ 2 := by nlinarith
  have hρ : ∀ i, Bounded_1 ((g + 1) ^ 2) (auxiliary_substitution_1 R i) := by
    rintro (j | b)
    · obtain ⟨-, house_zero_2, -⟩ := bombieri_lang_height_conjecture_holds_1 (Empty ⊕ (Fin P.n ⊕ Fin (P.M + 1))) Empty
        ((g + 1) ^ 2) 0 0 0
      exact house_zero_2
    · exact bounded_rename_of_le (bounded_rename_of_le (hRb b) _) _
  have hh' : Bounded_1 ((g + 1) ^ 2)
      (rename Sum.inr (rename Sum.inr h) : MvPolynomial (Empty ⊕ (Fin P.n ⊕ Fin (P.M + 1))) ℤ) :=
    bounded_rename_of_le (bounded_rename_of_le (effective_form_bound_mono hh hg) _) _
  obtain ⟨Q, hQb, h_ne_zero_368, h_loc_10945⟩ := het ((g + 1) ^ 2) ℚ P.K Empty (Fin P.n ⊕ Fin (P.M + 1))
    Empty.elim (Finset.univ.map Function.Embedding.inl) (auxiliary_substitution_1 R)
    (rename Sum.inr (rename Sum.inr h)) (Sum.elim (P.x ∘ T) P.x) hcard hρ hh'
    (aeval_coordinate_relations P.x T R hlo_118 hR1)
  have hx' : aeval (Sum.elim (P.x ∘ T) P.x)
      (subst (Empty.elim : Empty → ℚ) (rename Sum.inr (rename Sum.inr h))) = aeval P.x h := by
    rw [subst_rename_inr, aeval_map_algebraMap, aeval_rename]
    rfl
  rw [hx', aeval_subst_empty] at h_loc_10945
  let e : Empty ⊕ Option (Finset.univ.map (Function.Embedding.inl :
      Fin P.n ↪ Fin P.n ⊕ Fin (P.M + 1))) → Option (Fin P.n) :=
    Sum.elim Empty.elim (Option.map left_index_of_image)
  have he : Function.Injective e := by
    rintro (u | _ | t) (u' | _ | t') heq
    · exact u.elim
    · exact u.elim
    · exact u.elim
    · exact u'.elim
    · rfl
    · simp [e] at heq
    · exact u'.elim
    · simp [e] at heq
    · simp only [e, Sum.elim_inr, Option.map_some, Option.some.injEq] at heq
      congr 2
      apply Subtype.ext
      rw [← inl_left_index_eq t, ← inl_left_index_eq t', heq]
  have hR : rename e Q ≠ 0 := fun h0 => h_ne_zero_368 (by
    rw [(rename_injective e he) (h0.trans (map_zero _).symm)]
    simp [subst])
  refine bounded_coordinate_elimination P.x y T h (rename e Q) hR (bounded_rename_of_le hQb e) ?_ hhx hy hhy
  have hcomp : (fun o : Option (Fin P.n) => o.elim (aeval P.x h) (P.x ∘ T)) ∘ e =
      Sum.elim Empty.elim fun o => o.elim (aeval P.x h) fun t => Sum.elim (P.x ∘ T) P.x t.1 := by
    funext s
    rcases s with u | _ | t
    · exact u.elim
    · rfl
    · change P.x (T (left_index_of_image t)) = Sum.elim (P.x ∘ T) P.x t.1
      rw [← inl_left_index_eq t]
      rfl
  rw [aeval_rename, hcomp]
  exact h_loc_10945

private theorem cone_condition_of_prime_windows {K F ι : Type} [Field K] [Field F] (w : ι → K) (w' : ι → F)
    (hrel : Specialises_1 w w') (S : Set K)
    (hS : ∀ x ∈ S, ∃ a b : MvPolynomial ι ℤ, aeval w' b ≠ 0 ∧ aeval w b * x = aeval w a) :
    ∃ z : FieldValuedPoint K F, (∀ x ∈ S, x ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l := by
  let M₀ : Submonoid (MvPolynomial ι ℤ) :=
    { carrier := {p | aeval w' p ≠ 0}
      mul_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_mul] at hp hq ⊢
        exact mul_ne_zero hp hq
      one_mem' := by simp }
  have h_loc_3537 : ∀ s : M₀, aeval w' (s : MvPolynomial ι ℤ) ≠ 0 := fun s => s.2
  let ψ : Localization M₀ →+* K := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w).toRingHom) fun s => Ne.isUnit fun h => h_loc_3537 s (hrel _ h)
  let ψ' : Localization M₀ →+* F := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval w').toRingHom) fun s => Ne.isUnit (h_loc_3537 s)
  have hψ : ∀ p, ψ (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w p :=
    fun p => IsLocalization.lift_eq _ _
  have hψ' : ∀ p, ψ' (algebraMap (MvPolynomial ι ℤ) (Localization M₀) p) = aeval w' p :=
    fun p => IsLocalization.lift_eq _ _
  have exists_det_difference_representation : ∀ x ∈ RingHom.ker ψ, ψ' x = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, e⟩ := IsLocalization.surj M₀ x
    dsimp only at e
    have e₁ := congrArg ψ e
    have e₂ := congrArg ψ' e
    rw [map_mul, hψ, hψ, hx, zero_mul] at e₁
    rw [map_mul, hψ', hψ', hrel p e₁.symm] at e₂
    exact (mul_eq_zero.mp e₂).resolve_right (h_loc_3537 s)
  let φ : ψ.range →+* F :=
    (Ideal.Quotient.lift (RingHom.ker ψ) ψ' exists_det_difference_representation).comp
      (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have com_102 : ∀ x, (FieldValuedPoint.mk ψ.range φ).val (ψ x) = ψ' x := by
    intro x
    unfold FieldValuedPoint.val
    split_ifs with hm
    · have e : (RingHom.quotientKerEquivRange ψ).symm ⟨ψ x, hm⟩ =
          Ideal.Quotient.mk (RingHom.ker ψ) x := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
        Ideal.Quotient.lift_mk]
    · exact absurd (RingHom.mem_range_self ψ x) hm
  refine ⟨FieldValuedPoint.mk ψ.range φ, fun x hx => ?_, fun l => ⟨?_, ?_⟩⟩
  · change x ∈ ψ.range
    obtain ⟨a, b, hb, hab⟩ := hS x hx
    have e := congrArg ψ (IsLocalization.mk'_spec (Localization M₀) a (⟨b, hb⟩ : M₀))
    rw [map_mul, hψ, hψ, mul_comm] at e
    have hbw : aeval w b ≠ 0 := fun h => hb (hrel _ h)
    exact RingHom.mem_range.mpr ⟨_, mul_left_cancel₀ hbw (e.trans hab.symm)⟩
  · change w l ∈ ψ.range
    exact RingHom.mem_range.mpr ⟨algebraMap _ _ (X l), by rw [hψ, aeval_X]⟩
  · have e := com_102 (algebraMap (MvPolynomial ι ℤ) (Localization M₀) (X l))
    rwa [hψ, hψ', aeval_X, aeval_X] at e

theorem number_field_polynomial_bound_107 : homogeneous_ratio_condition := by
  intro a G G' exists_square_parameter_configuration h_loc_14243 het g P T ha h_loc_24806 F _ y hy
  by_cases hex : ∃ h : MvPolynomial (Fin (P.M + 1)) ℤ, Bounded_1 g h ∧ aeval P.x h ≠ 0 ∧ aeval y h = 0
  · obtain ⟨h, hh, hhx, hhy⟩ := hex
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1209⟩ := height_index_specialization h_loc_14243 het ha h_loc_24806 hy hh hhx hhy
    exact Or.inl ⟨H, h_ne_zero_173, effective_form_bound_mono h_loc_24104 (combine_iterate_bounds exists_square_parameter_configuration g), h_mem_1209⟩
  · simp only [not_exists, not_and] at hex
    obtain ⟨z, h_mem_158, hzx⟩ := cone_condition_of_prime_windows P.x y hy {f | Quo_100 g P.x f}
      fun f ⟨a', b', _, hb', hbx, hab⟩ => ⟨a', b', hex b' hb' hbx, hab⟩
    exact Or.inr ⟨z, fun f hf => h_mem_158 f hf, hzx⟩

end w_arith.V.CoprimeSumHypotheses
