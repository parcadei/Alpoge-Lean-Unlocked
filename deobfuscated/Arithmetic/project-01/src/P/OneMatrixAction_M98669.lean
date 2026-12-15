import P.WedgeDerivativePullbackSmul_M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace NumberFieldPolynomials_1
namespace M
open Polynomial NumberFieldPolynomials_1.RationalBoxApproximation
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

def mono (de k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (de - k)

@[simp] theorem monomial_zero_exponent (de k : ℕ) : mono de k 0 = k := by simp [mono]
@[simp] theorem mono_one (de k : ℕ) : mono de k 1 = de - k := by simp [mono]

theorem binary_form_eq_sum_monomials {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    F = ∑ k : Fin (de + 1), MvPolynomial.monomial (mono de k) (F.coeff (mono de k)) := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m 0 + m 1 = de
  · have hk : m 0 < de + 1 := by omega
    rw [Finset.sum_eq_single ⟨m 0, hk⟩]
    · have : mono de (m 0) = m := by
        ext i; fin_cases i <;> simp <;> omega
      simp [this]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext (by simpa using congrArg (fun d => d 0) h))
    · simp
  · rw [hF.coeff_eq_zero]
    · symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro h
      apply hm
      subst h
      have := b.isLt
      simp
      omega
    · rw [Finsupp.degree_eq_sum]; simpa [Fin.sum_univ_two] using hm

theorem eval₂_eq {L : Type*} [CommSemiring L] (φ : K →+* L) (v : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ v F =
      ∑ k : Fin (de + 1), φ (F.coeff (mono de k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  conv_lhs => rw [binary_form_eq_sum_monomials hF]
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [Fin.prod_univ_two]

theorem eval_binary_homogeneous_form (v : Fin 2 → K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval v F =
      ∑ k : Fin (de + 1), F.coeff (mono de k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) :=
  eval₂_eq (RingHom.id K) v hF

theorem eval₂_smul {L : Type*} [CommSemiring L] (φ : K →+* L) (c : L) (w : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ (c • w) F = c ^ de * MvPolynomial.eval₂ φ w F := by
  rw [eval₂_eq φ _ hF, eval₂_eq φ _ hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) + (de - k) = de := Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)
  have hc : c ^ de = c ^ (k : ℕ) * c ^ (de - k) := by rw [← pow_add, hk]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hc]
  ring

theorem homogeneous_eval_one_zero {L : Type*} [CommSemiring L] (φ : K →+* L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ ![1, 0] F = φ (F.coeff (mono de de)) := by
  rw [eval₂_eq φ _ hF, Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have hb' : de - (b : ℕ) ≠ 0 := by
      have := b.isLt
      have : (b : ℕ) ≠ de := fun h => hb (Fin.ext (by simpa using h))
      omega
    simp [zero_pow hb']
  · simp

theorem dehomogenization_eq_sum {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    vanishing_of_homogeneous_saturation F = ∑ k : Fin (de + 1), Polynomial.C (F.coeff (mono de k)) * Polynomial.X ^ (k : ℕ) := by
  rw [vanishing_of_homogeneous_saturation, MvPolynomial.aeval_def, eval₂_eq _ _ hF]
  simp [Polynomial.algebraMap_eq]

theorem coeff_dehomogenization {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) (k : Fin (de + 1)) :
    (vanishing_of_homogeneous_saturation F).coeff k = F.coeff (mono de k) := by
  rw [dehomogenization_eq_sum hF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Fin.ext h.symm)
  · simp

theorem dehomogenized_top_coeff {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (vanishing_of_homogeneous_saturation F).coeff de = F.coeff (mono de de) := by
  simpa using coeff_dehomogenization hF (Fin.last de)

theorem nat_degree_vanishing_of_homogeneous_saturation_le {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (vanishing_of_homogeneous_saturation F).natDegree ≤ de := by
  rw [dehomogenization_eq_sum hF]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

theorem dehomogenize_eval_eq_eval_pair {L : Type*} [CommSemiring L] (φ : K →+* L) (t : L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (vanishing_of_homogeneous_saturation F).eval₂ φ t = MvPolynomial.eval₂ φ ![t, 1] F := by
  rw [dehomogenization_eq_sum hF, eval₂_eq φ _ hF, Polynomial.eval₂_finsetSum]
  simp

theorem eval_dehomogenized_binary (t : K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (vanishing_of_homogeneous_saturation F).eval t = MvPolynomial.eval ![t, 1] F := by
  rw [← Polynomial.eval₂_id, dehomogenize_eval_eq_eval_pair (RingHom.id K) t hF]
  rfl

theorem affine_pair_ne_zero (t : K) : (![t, 1] : Fin 2 → K) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp at this

theorem coprime_dehomogenizations (f : HomogeneousBinaryMap K de) : IsCoprime (vanishing_of_homogeneous_saturation f.F) (vanishing_of_homogeneous_saturation f.G) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)
    (vanishing_of_homogeneous_saturation f.F) (vanishing_of_homogeneous_saturation f.G)).2 fun a => ?_
  rw [Polynomial.aeval_def, Polynomial.aeval_def, dehomogenize_eval_eq_eval_pair _ _ f.first_coordinate_spec, dehomogenize_eval_eq_eval_pair _ _ f.second_coordinate_spec,
    ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def]
  exact f.eq_zero_of_residue_pairings _ (affine_pair_ne_zero a)

theorem leading_coeff_ne_zero_or (f : HomogeneousBinaryMap K de) :
    f.F.coeff (mono de de) ≠ 0 ∨ f.G.coeff (mono de de) ≠ 0 := by
  have h := f.eq_zero_of_residue_pairings ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, homogeneous_eval_one_zero _ f.first_coordinate_spec,
    homogeneous_eval_one_zero _ f.second_coordinate_spec] at h
  rcases h with h | h
  · exact Or.inl fun h0 => h (by rw [h0, map_zero])
  · exact Or.inr fun h0 => h (by rw [h0, map_zero])

theorem no_common_projective_zero (f : HomogeneousBinaryMap K de) {E : Type*} [Field E] (φ : K →+* E) (v : Fin 2 → E)
    (wed_100 : v ≠ 0) : MvPolynomial.eval₂ φ v f.F ≠ 0 ∨ MvPolynomial.eval₂ φ v f.G ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hv1 : v 1 = 0
  · have height_cons_one_le_sum : v 0 ≠ 0 := by
      intro h0; apply wed_100; funext i; fin_cases i <;> simp [h0, hv1]
    have h_loc_23247 : v = v 0 • ![1, 0] := by
      funext i; fin_cases i <;> simp [hv1]
    rw [h_loc_23247, eval₂_smul φ _ _ f.first_coordinate_spec, homogeneous_eval_one_zero φ f.first_coordinate_spec] at h1
    rw [h_loc_23247, eval₂_smul φ _ _ f.second_coordinate_spec, homogeneous_eval_one_zero φ f.second_coordinate_spec] at h2
    have hp : v 0 ^ de ≠ 0 := pow_ne_zero _ height_cons_one_le_sum
    rcases leading_coeff_ne_zero_or f with h | h
    · exact h (φ.injective (by simpa [hp] using h1))
    · exact h (φ.injective (by simpa [hp] using h2))
  · have h_loc_23247 : v = v 1 • ![v 0 / v 1, 1] := by
      funext i
      fin_cases i
      · simp
        field_simp
      · simp
    rw [h_loc_23247, eval₂_smul φ _ _ f.first_coordinate_spec, ← dehomogenize_eval_eq_eval_pair φ _ f.first_coordinate_spec] at h1
    rw [h_loc_23247, eval₂_smul φ _ _ f.second_coordinate_spec, ← dehomogenize_eval_eq_eval_pair φ _ f.second_coordinate_spec] at h2
    have hp : v 1 ^ de ≠ 0 := pow_ne_zero _ hv1
    have e1 : (vanishing_of_homogeneous_saturation f.F).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h1
    have e2 : (vanishing_of_homogeneous_saturation f.G).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h2
    obtain ⟨a, b, hab⟩ := coprime_dehomogenizations f
    have := congrArg (Polynomial.eval₂ φ (v 0 / v 1)) hab
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, e1, e2] at this

theorem binary_map_apply_eq_sum (f : HomogeneousBinaryMap K de) (v : Fin 2 → K) (i : Fin 2) :
    f.arithmeticAction_1 v i = ∑ k : Fin (de + 1),
      indexed_coefficients de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  have h0 := eval_binary_homogeneous_form v f.first_coordinate_spec
  have h1 := eval_binary_homogeneous_form v f.second_coordinate_spec
  fin_cases i
  · simpa [HomogeneousBinaryMap.arithmeticAction_1, indexed_coefficients, mono] using h0
  · simpa [HomogeneousBinaryMap.arithmeticAction_1, indexed_coefficients, mono] using h1

theorem one_matrix_action (f : HomogeneousBinaryMap K de) (x : K) :
    f.arithmeticAction_1 ![x, 1] = ![(vanishing_of_homogeneous_saturation f.F).eval x, (vanishing_of_homogeneous_saturation f.G).eval x] := by
  funext i
  fin_cases i <;> simp [HomogeneousBinaryMap.arithmeticAction_1, eval_dehomogenized_binary x f.first_coordinate_spec, eval_dehomogenized_binary x f.second_coordinate_spec]

theorem matrix_action_smul (f : HomogeneousBinaryMap K de) (c : K) (v : Fin 2 → K) :
    f.arithmeticAction_1 (c • v) = c ^ de • f.arithmeticAction_1 v := by
  have hs : ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous de →
      MvPolynomial.eval (c • v) P = c ^ de * MvPolynomial.eval v P :=
    fun P hP => eval₂_smul (RingHom.id K) c v hP
  funext i
  fin_cases i <;> simp [HomogeneousBinaryMap.arithmeticAction_1, hs _ f.first_coordinate_spec, hs _ f.second_coordinate_spec]

theorem binary_action_ne_zero (f : HomogeneousBinaryMap K de) (v : Fin 2 → K) (wed_100 : v ≠ 0) : f.arithmeticAction_1 v ≠ 0 := by
  intro h
  rcases no_common_projective_zero f (RingHom.id K) v wed_100 with h' | h'
  · exact h' (by simpa [HomogeneousBinaryMap.arithmeticAction_1] using congrFun h 0)
  · exact h' (by simpa [HomogeneousBinaryMap.arithmeticAction_1] using congrFun h 1)

theorem integer_exponents_for_box_approximation : RationalBoxApproximation.integer_exponent_data := by
  intro K _ de f
  refine ⟨nat_degree_vanishing_of_homogeneous_saturation_le f.first_coordinate_spec, nat_degree_vanishing_of_homogeneous_saturation_le f.second_coordinate_spec, coprime_dehomogenizations f, ?_, ?_, binary_map_apply_eq_sum f,
    one_matrix_action f, binary_action_ne_zero f, matrix_action_smul f⟩
  · rw [dehomogenized_top_coeff f.first_coordinate_spec, dehomogenized_top_coeff f.second_coordinate_spec]
    exact leading_coeff_ne_zero_or f
  · intro k
    exact ⟨(coeff_dehomogenization f.first_coordinate_spec k).symm, (coeff_dehomogenization f.second_coordinate_spec k).symm⟩


theorem binary_action_infinity (f : HomogeneousBinaryMap K de) :
    f.arithmeticAction_1 ![1, 0] = ![f.F.coeff (mono de de), f.G.coeff (mono de de)] := by
  have h0 : MvPolynomial.eval ![1, 0] f.F = _ := homogeneous_eval_one_zero (RingHom.id K) f.first_coordinate_spec
  have h1 : MvPolynomial.eval ![1, 0] f.G = _ := homogeneous_eval_one_zero (RingHom.id K) f.second_coordinate_spec
  funext i
  fin_cases i <;> simp [HomogeneousBinaryMap.arithmeticAction_1, h0, h1]

theorem projective_cross_product_zero (w : Fin 2 → K) (y : Option K) (h : adapted_coordinate_lift w = y) :
    derivation_embedding_entry_1 y 1 * w 0 - derivation_embedding_entry_1 y 0 * w 1 = 0 := by
  subst h
  unfold adapted_coordinate_lift
  split_ifs with h1
  · simp [derivation_embedding_entry_1, h1]
  · simp [derivation_embedding_entry_1, h1]

theorem projective_coordinate_ne_zero (y : Option K) : derivation_embedding_entry_1 y 0 ≠ 0 ∨ derivation_embedding_entry_1 y 1 ≠ 0 := by
  cases y with
  | none => left; simp [derivation_embedding_entry_1]
  | some b => right; simp [derivation_embedding_entry_1]

theorem period_series_relation (P Q : K[X]) (hde : 1 ≤ de) (h_loc_13041 : P.natDegree ≤ de) (h_loc_7783 : Q.natDegree ≤ de)
    (hcop : IsCoprime P Q) (htop : P.coeff de ≠ 0 ∨ Q.coeff de ≠ 0) (frame_residual mixed_anticommutator_eq_scaled_delta : K)
    (hy : frame_residual ≠ 0 ∨ mixed_anticommutator_eq_scaled_delta ≠ 0) (T : Finset (Option K))
    (hsome : ∀ a : K, some a ∈ T → mixed_anticommutator_eq_scaled_delta * P.eval a - frame_residual * Q.eval a = 0)
    (hnone : none ∈ T → mixed_anticommutator_eq_scaled_delta * P.coeff de - frame_residual * Q.coeff de = 0) : T.card ≤ de := by
  let R : K[X] := Polynomial.C mixed_anticommutator_eq_scaled_delta * P - Polynomial.C frame_residual * Q
  have h_loc_13445 : R.natDegree ≤ de :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans h_loc_13041)
      ((Polynomial.natDegree_C_mul_le _ _).trans h_loc_7783))
  have hlo_118 : R ≠ 0 := by
    intro h0
    have e : Polynomial.C mixed_anticommutator_eq_scaled_delta * P = Polynomial.C frame_residual * Q := sub_eq_zero.mp h0
    obtain ⟨a, b, hab⟩ := hcop
    have hc : P.natDegree = 0 ∧ Q.natDegree = 0 := by
      by_cases hy1 : mixed_anticommutator_eq_scaled_delta = 0
      · have hy0 : frame_residual ≠ 0 := hy.resolve_right (not_not.mpr hy1)
        have h_ne_zero_368 : Q = 0 := by
          rw [hy1, map_zero, zero_mul] at e
          exact (mul_eq_zero.mp e.symm).resolve_left (Polynomial.C_ne_zero.mpr hy0)
        rw [h_ne_zero_368, mul_zero, add_zero] at hab
        exact ⟨Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right a hab),
          by simp [h_ne_zero_368]⟩
      · have hPc : P = Polynomial.C (mixed_anticommutator_eq_scaled_delta⁻¹ * frame_residual) * Q := by
          rw [map_mul, mul_assoc, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy1, map_one, one_mul]
        have h1 : (a * Polynomial.C (mixed_anticommutator_eq_scaled_delta⁻¹ * frame_residual) + b) * Q = 1 := by rw [← hab, hPc]; ring
        have hQ : Q.natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ h1)
        refine ⟨?_, hQ⟩
        rw [hPc]
        exact Nat.le_zero.mp ((Polynomial.natDegree_C_mul_le _ _).trans hQ.le)
    obtain ⟨hc1, nor_101⟩ := hc
    have hP0 : P.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h_ne_zero_368 : Q.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rcases htop with h | h <;> contradiction
  have hsub : ∀ x ∈ T, x = none ∨ ∃ a ∈ R.roots.toFinset, some a = x := by
    intro x hx
    cases x with
    | none => exact Or.inl rfl
    | some a =>
      right
      refine ⟨a, ?_, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hlo_118, Polynomial.IsRoot.def]
      simpa [R] using hsome a hx
  by_cases hn : none ∈ T
  · have hlt : R.natDegree < de := by
      refine lt_of_le_of_ne h_loc_13445 fun heq => hlo_118 ?_
      rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, heq]
      simpa [R] using hnone hn
    have hT : T ⊆ insert none (R.roots.toFinset.image some) := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    calc T.card ≤ (insert none (R.roots.toFinset.image some)).card := Finset.card_le_card hT
      _ ≤ (R.roots.toFinset.image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ R.roots.toFinset.card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ R.roots.card + 1 := by gcongr; exact Multiset.toFinset_card_le _
      _ ≤ R.natDegree + 1 := by gcongr; exact Polynomial.card_roots' _
      _ ≤ de := by omega
  · have hT : T ⊆ R.roots.toFinset.image some := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · subst h; exact absurd hx hn
      · exact Finset.mem_image_of_mem _ ha
    calc T.card ≤ (R.roots.toFinset.image some).card := Finset.card_le_card hT
      _ ≤ R.roots.toFinset.card := Finset.card_image_le
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ de := h_loc_13445

theorem rational_box_approximation : RationalBoxApproximation.projection_extension_condition := by
  intro K _ de f y T hde hT
  refine period_series_relation (vanishing_of_homogeneous_saturation f.F) (vanishing_of_homogeneous_saturation f.G) hde (nat_degree_vanishing_of_homogeneous_saturation_le f.first_coordinate_spec) (nat_degree_vanishing_of_homogeneous_saturation_le f.second_coordinate_spec)
    (coprime_dehomogenizations f) ?_ (derivation_embedding_entry_1 y 0) (derivation_embedding_entry_1 y 1) (projective_coordinate_ne_zero y) T ?_ ?_
  · rw [dehomogenized_top_coeff f.first_coordinate_spec, dehomogenized_top_coeff f.second_coordinate_spec]
    exact leading_coeff_ne_zero_or f
  · intro a ha
    have h0 : prime_degree_bounds_map_cast_int_matrix f (some a) = y := hT (some a) ha
    have hp : derivation_embedding_entry_1 (some a) = ![a, 1] := rfl
    rw [prime_degree_bounds_map_cast_int_matrix, hp, one_matrix_action] at h0
    have h := projective_cross_product_zero _ y h0
    simpa using h
  · intro hn
    have h0 : prime_degree_bounds_map_cast_int_matrix f none = y := hT none hn
    have hp : derivation_embedding_entry_1 (none : Option K) = ![1, 0] := rfl
    rw [prime_degree_bounds_map_cast_int_matrix, hp, binary_action_infinity] at h0
    have h := projective_cross_product_zero _ y h0
    simpa [dehomogenized_top_coeff f.first_coordinate_spec, dehomogenized_top_coeff f.second_coordinate_spec] using h

def comp {a b e : ℕ} (f : HomogeneousBinaryMap K a) (g : HomogeneousBinaryMap K b) (h : e = b * a) : HomogeneousBinaryMap K e where
  F := MvPolynomial.bind₁ ![g.F, g.G] f.F
  G := MvPolynomial.bind₁ ![g.F, g.G] f.G
  first_coordinate_spec := by
    rw [h]
    exact f.first_coordinate_spec.aeval _ fun i => by fin_cases i <;> simp [g.first_coordinate_spec, g.second_coordinate_spec]
  second_coordinate_spec := by
    rw [h]
    exact f.second_coordinate_spec.aeval _ fun i => by fin_cases i <;> simp [g.first_coordinate_spec, g.second_coordinate_spec]
  eq_zero_of_residue_pairings v wed_100 := by
    have hw : (fun i => MvPolynomial.aeval v (![g.F, g.G] i)) =
        ![MvPolynomial.aeval v g.F, MvPolynomial.aeval v g.G] := by
      funext i; fin_cases i <;> rfl
    rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁, hw]
    apply f.eq_zero_of_residue_pairings
    intro h0
    rcases g.eq_zero_of_residue_pairings v wed_100 with h1 | h1
    · exact h1 (by simpa using congrFun h0 0)
    · exact h1 (by simpa using congrFun h0 1)

theorem homogeneous_binary_comp_apply {a b e : ℕ} (f : HomogeneousBinaryMap K a) (g : HomogeneousBinaryMap K b) (h : e = b * a)
    (v : Fin 2 → K) : (comp f g h).arithmeticAction_1 v = f.arithmeticAction_1 (g.arithmeticAction_1 v) := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) v (![g.F, g.G] i)) = g.arithmeticAction_1 v := by
    funext i; fin_cases i <;> rfl
  have key : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.eval v (MvPolynomial.bind₁ ![g.F, g.G] P) = MvPolynomial.eval (g.arithmeticAction_1 v) P := by
    intro P
    change MvPolynomial.eval₂Hom (RingHom.id K) v (MvPolynomial.bind₁ ![g.F, g.G] P) =
      MvPolynomial.eval₂Hom (RingHom.id K) (g.arithmeticAction_1 v) P
    rw [MvPolynomial.eval₂Hom_bind₁, hw]
  funext i
  fin_cases i
  · exact key f.F
  · exact key f.G

def identity_binary_map (e : ℕ) (h : e = 1) : HomogeneousBinaryMap K e where
  F := MvPolynomial.X 0
  G := MvPolynomial.X 1
  first_coordinate_spec := by rw [h]; exact MvPolynomial.isHomogeneous_X K 0
  second_coordinate_spec := by rw [h]; exact MvPolynomial.isHomogeneous_X K 1
  eq_zero_of_residue_pairings v wed_100 := by
    by_contra hc
    simp only [not_or, ne_eq, not_not, MvPolynomial.aeval_X] at hc
    apply wed_100
    funext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2

theorem degree_one_action (e : ℕ) (h : e = 1) (v : Fin 2 → K) : (identity_binary_map (K := K) e h).arithmeticAction_1 v = v := by
  funext i
  fin_cases i <;> simp [HomogeneousBinaryMap.arithmeticAction_1, identity_binary_map]

noncomputable def iterated_finite_family_bound (f : HomogeneousBinaryMap K de) : (n : ℕ) → HomogeneousBinaryMap K (de ^ n)
  | 0 => identity_binary_map _ (pow_zero de)
  | n + 1 => comp f (iterated_finite_family_bound f n) (pow_succ de n)

theorem arithmetic_action_iterate (f : HomogeneousBinaryMap K de) (n : ℕ) (v : Fin 2 → K) : (iterated_finite_family_bound f n).arithmeticAction_1 v = f.arithmeticAction_1^[n] v := by
  induction n with
  | zero => rw [iterated_finite_family_bound]; exact degree_one_action _ _ v
  | succ n ih => rw [iterated_finite_family_bound, homogeneous_binary_comp_apply, ih, Function.iterate_succ_apply']

theorem valued_extension_of_modular_matrix : RationalBoxApproximation.valued_number_field_extension_property := fun _ _ _ n f => ⟨iterated_finite_family_bound f n, arithmetic_action_iterate f n⟩

theorem rational_box_field_condition : RationalBoxApproximation.arithmetic_polynomial_hypothesis_4 := by
  intro K L _ _ _ _ s de f
  refine ⟨⟨MvPolynomial.C 1 * f.F.map s, MvPolynomial.C 1 * f.G.map s, ?_, ?_, ?_⟩, 1, one_ne_zero,
    rfl, rfl⟩
  · simpa using f.first_coordinate_spec.map s
  · simpa using f.second_coordinate_spec.map s
  · intro v wed_100
    simp only [map_one, one_mul, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact no_common_projective_zero f _ v wed_100

end M
end NumberFieldPolynomials_1
