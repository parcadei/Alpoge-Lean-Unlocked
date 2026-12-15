import P.AnalyticLocalSection_M94713

noncomputable section

open MvPolynomial
open scoped Matrix

namespace ProjectiveVarieties_1

namespace derivative_independence

variable {N : ℕ} {A : Type} [CommRing A]

def sig (M : Matrix (Fin N) (Fin N) A) : is_polynomial_map N A →+* is_polynomial_map N A :=
  (aeval (fun i => ∑ j, C (M i j) * X j) : is_polynomial_map N A →ₐ[A] is_polynomial_map N A).toRingHom

lemma sig_eq_substitution (M : Matrix (Fin N) (Fin N) A) (F : is_polynomial_map N A) : sig M F = SmoothHypersurfaces_1.subst M F := rfl

lemma sig_constant (M : Matrix (Fin N) (Fin N) A) (a : A) : sig M (C a) = C a := by
  rw [sig_eq_substitution, SmoothHypersurfaces_1.subst, aeval_C]
  rfl

lemma subst_variable (M : Matrix (Fin N) (Fin N) A) (l : Fin N) :
    SmoothHypersurfaces_1.subst M (X l : is_polynomial_map N A) = ∑ j, C (M l j) * X j := by
  simp [SmoothHypersurfaces_1.subst]

lemma move_ideal_eq_map (g : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) : move g I = I.map (sig g.val) := rfl

lemma comp (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (M M' : Matrix (Fin N) (Fin N) A) (F : is_polynomial_map N A) :
    SmoothHypersurfaces_1.subst M' (SmoothHypersurfaces_1.subst M F) = SmoothHypersurfaces_1.subst (M * M') F := (exists_subst_hom_preserving_constant N A F).2.1 M M'

lemma subst_inv_subst (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (F : is_polynomial_map N A) :
    SmoothHypersurfaces_1.subst g⁻¹.val (SmoothHypersurfaces_1.subst g.val F) = F := by
  rw [comp exists_subst_hom_preserving_constant, Units.mul_inv, (exists_subst_hom_preserving_constant N A F).1]

lemma subst_inverse_cancel (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (F : is_polynomial_map N A) :
    SmoothHypersurfaces_1.subst g.val (SmoothHypersurfaces_1.subst g⁻¹.val F) = F := by
  rw [comp exists_subst_hom_preserving_constant, Units.inv_mul, (exists_subst_hom_preserving_constant N A F).1]

lemma mem_move_iff (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) (f : is_polynomial_map N A) :
    f ∈ move g I ↔ SmoothHypersurfaces_1.subst g⁻¹.val f ∈ I := by
  rw [move_ideal_eq_map]
  constructor
  · intro hf
    have hle : I.map (sig g.val) ≤ I.comap (sig g⁻¹.val) := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_comap, sig_eq_substitution, sig_eq_substitution, subst_inv_subst exists_subst_hom_preserving_constant]
      exact hp
    have h2 := hle hf
    rwa [Ideal.mem_comap, sig_eq_substitution] at h2
  · intro hf
    have h2 := Ideal.mem_map_of_mem (sig g.val) hf
    rwa [sig_eq_substitution, subst_inverse_cancel exists_subst_hom_preserving_constant] at h2

lemma subst_mem_move_iff (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) (f : is_polynomial_map N A) :
    SmoothHypersurfaces_1.subst g.val f ∈ move g I ↔ f ∈ I := by
  rw [mem_move_iff exists_subst_hom_preserving_constant, subst_inv_subst exists_subst_hom_preserving_constant]

lemma move_one (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (I : Ideal (is_polynomial_map N A)) : move 1 I = I := by
  ext f
  rw [mem_move_iff exists_subst_hom_preserving_constant, inv_one, Units.val_one, (exists_subst_hom_preserving_constant N A f).1]

lemma move_move_eq_move_mul (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g h : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) :
    move h (move g I) = move (g * h) I := by
  ext f
  rw [mem_move_iff exists_subst_hom_preserving_constant, mem_move_iff exists_subst_hom_preserving_constant, mem_move_iff exists_subst_hom_preserving_constant, comp exists_subst_hom_preserving_constant, mul_inv_rev, Units.val_mul]

def homogeneous_gradient_estimate {R : Type} [CommRing R] (I : Ideal R) (F : R) : Ideal R where
  carrier := {p | p * F ∈ I}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * F ∈ I
    rw [add_mul]
    exact I.add_mem ha hb
  zero_mem' := by
    show (0 : R) * F ∈ I
    rw [zero_mul]
    exact I.zero_mem
  smul_mem' := fun c p hp => by
    show c • p * F ∈ I
    rw [smul_eq_mul, mul_assoc]
    exact I.mul_mem_left c hp

lemma inv_product_pos_and_le_inv_mul_pow {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (F : R) (y a : ι → R)
    (hy : ∀ j, ∃ e : ℕ, y j ^ e * F ∈ I) : ∃ e : ℕ, (∑ j, a j * y j) ^ e * F ∈ I := by
  have hr : (∑ j, a j * y j) ∈ (homogeneous_gradient_estimate I F).radical := by
    refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
    obtain ⟨e, he⟩ := hy j
    exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical (show y j ^ e ∈ homogeneous_gradient_estimate I F from he))
  obtain ⟨e, he⟩ : ∃ e : ℕ, (∑ j, a j * y j) ^ e ∈ homogeneous_gradient_estimate I F := hr
  exact ⟨e, he⟩

lemma variable_eq_sum_inverse_subst (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (l : Fin N) :
    (X l : is_polynomial_map N A) = ∑ j, C (g.val l j) * SmoothHypersurfaces_1.subst g⁻¹.val (X j) := by
  calc (X l : is_polynomial_map N A) = SmoothHypersurfaces_1.subst g⁻¹.val (SmoothHypersurfaces_1.subst g.val (X l)) := (subst_inv_subst exists_subst_hom_preserving_constant g _).symm
    _ = _ := by
      rw [subst_variable]
      simp only [← sig_eq_substitution, map_sum, map_mul, sig_constant]

lemma lattice_multiple_commutes_with_move (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) :
    exists_nsmul_mem_lattice_span (move g I) = move g (exists_nsmul_mem_lattice_span I) := by
  ext f
  rw [mem_move_iff exists_subst_hom_preserving_constant g (exists_nsmul_mem_lattice_span I)]
  have key : ∀ (l : Fin N) (e : ℕ), X l ^ e * f ∈ move g I ↔
      SmoothHypersurfaces_1.subst g⁻¹.val (X l) ^ e * SmoothHypersurfaces_1.subst g⁻¹.val f ∈ I := by
    intro l e
    simp only [mem_move_iff exists_subst_hom_preserving_constant, ← sig_eq_substitution, map_mul, map_pow]
  show (∀ l, ∃ e : ℕ, X l ^ e * f ∈ move g I) ↔ ∀ l, ∃ e : ℕ, X l ^ e * SmoothHypersurfaces_1.subst g⁻¹.val f ∈ I
  simp only [key]
  constructor
  · intro h l
    rw [variable_eq_sum_inverse_subst exists_subst_hom_preserving_constant g l]
    exact inv_product_pos_and_le_inv_mul_pow I _ (fun j => SmoothHypersurfaces_1.subst g⁻¹.val (X j)) (fun j => C (g.val l j)) h
  · intro h l
    rw [subst_variable]
    exact inv_product_pos_and_le_inv_mul_pow I _ X (fun j => C (g⁻¹.val l j)) h

lemma gen_subst_eq_move (g : GL (Fin N) A) {J : Type} (G : J → is_polynomial_map N A) :
    gen (fun j => SmoothHypersurfaces_1.subst g.val (G j)) = move g (gen G) := by
  unfold gen
  rw [move_ideal_eq_map, Ideal.map_span, ← Set.range_comp]
  try rfl

lemma map_move_ideal (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) {B : Type} [CommRing B]
    (ψ : A →+* B) : (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ)) := by
  rw [move_ideal_eq_map, move_ideal_eq_map, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun F => ((exists_subst_hom_preserving_constant N A F).2.2.2.2.2.1 B ψ).1 g.val

lemma eval_subst_eq_nested_eval {k : Type} [CommRing k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A) (x : Fin N → k)
    (F : is_polynomial_map N A) : eval₂ φ x (SmoothHypersurfaces_1.subst M F) = eval₂ φ ((M.map φ) *ᵥ x) F := by
  have h : (eval₂Hom φ x).comp (sig M) = eval₂Hom φ ((M.map φ) *ᵥ x) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [sig_constant]
    · simp [sig_eq_substitution, subst_variable, Matrix.mulVec, dotProduct]
  exact congrArg (fun r : is_polynomial_map N A →+* k => r F) h

lemma mul_vec_ne_zero_coordinate {k : Type} [CommRing k] (u : GL (Fin N) k) (x : Fin N → k) :
    u.val *ᵥ x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    exact h (by rw [hx, Matrix.mulVec_zero])
  · intro h hx
    apply h
    have : u⁻¹.val *ᵥ (u.val *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [← this, hx, Matrix.mulVec_zero]

lemma evaluation_move_iff (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) {k : Type} [Field k]
    (φ : A →+* k) (x : Fin N → k) : power_series_evaluation_condition (move g I) φ x ↔ power_series_evaluation_condition I φ ((g.val.map φ) *ᵥ x) := by
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  unfold power_series_evaluation_condition
  rw [← hu, mul_vec_ne_zero_coordinate]
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · have := h _ ((subst_mem_move_iff exists_subst_hom_preserving_constant g I f).2 hf)
    rwa [eval_subst_eq_nested_eval, ← hu] at this
  · rw [← subst_inverse_cancel exists_subst_hom_preserving_constant g f, eval_subst_eq_nested_eval, ← hu]
    exact h _ ((mem_move_iff exists_subst_hom_preserving_constant g I f).1 hf)

lemma value_direct_sum_ge_log_card (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) {k : Type} [Field k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A)
    (x w : Fin N → k) (F : is_polynomial_map N A) : ∑ i, eval₂ φ x (pderiv i (SmoothHypersurfaces_1.subst M F)) * w i =
      ∑ i, eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) * ((M.map φ) *ᵥ w) i := by
  have h1 : ∀ j, eval₂ φ x (pderiv j (SmoothHypersurfaces_1.subst M F)) =
      ∑ i, M.map φ i j * eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) := by
    intro j
    have := (exists_subst_hom_preserving_constant N k (map φ F)).2.2.2.2.2.2.2.1 (M.map φ) x j
    rw [← ((exists_subst_hom_preserving_constant N A F).2.2.2.2.2.1 k φ).1 M] at this
    simpa only [pderiv_map, eval_map] using this
  simp only [h1, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma mem_tangent_move_iff (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) {k : Type} [Field k]
    (φ : A →+* k) (x w : Fin N → k) : w ∈ tangent_1 (move g I) φ x ↔
      (g.val.map φ) *ᵥ w ∈ tangent_1 I φ ((g.val.map φ) *ᵥ x) := by
  simp only [tangent_1, Set.mem_ofPred_eq]
  constructor
  · intro h f hf
    have := h _ ((subst_mem_move_iff exists_subst_hom_preserving_constant g I f).2 hf)
    rwa [value_direct_sum_ge_log_card exists_subst_hom_preserving_constant] at this
  · intro h f hf
    rw [← subst_inverse_cancel exists_subst_hom_preserving_constant g f, value_direct_sum_ge_log_card exists_subst_hom_preserving_constant]
    exact h _ ((mem_move_iff exists_subst_hom_preserving_constant g I f).1 hf)

lemma direction_condition_of_move (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) (hI : polynomial_direction_condition_1 I) :
    polynomial_direction_condition_1 (move g I) := by
  intro k _ _ φ l hl
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  have h2 : l ᵥ* u⁻¹.val = 0 := by
    refine hI k φ _ fun y hy => ?_
    have hx : power_series_evaluation_condition (move g I) φ (u⁻¹.val *ᵥ y) := by
      rw [evaluation_move_iff exists_subst_hom_preserving_constant, ← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact hy
    have h3 := hl _ hx
    change l ⬝ᵥ (u⁻¹.val *ᵥ y) = 0 at h3
    change (l ᵥ* u⁻¹.val) ⬝ᵥ y = 0
    rwa [Matrix.dotProduct_mulVec] at h3
  calc l = (l ᵥ* u⁻¹.val) ᵥ* u.val := by
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    _ = 0 := by rw [h2, Matrix.zero_vecMul]

lemma homogeneous_component_rename_mul_pow (c q : is_polynomial_map N A) (e D : ℕ) (hq : q.IsHomogeneous e) :
    homogeneousComponent (D + e) (c * q) = homogeneousComponent D c * q := by
  have step : ∀ i, homogeneousComponent (D + e) (homogeneousComponent i c * q) =
      if D = i then homogeneousComponent i c * q else 0 := by
    intro i
    rw [homogeneousComponent_of_mem (m := D + e) (n := i + e) (p := homogeneousComponent i c * q)
      ((homogeneousComponent_isHomogeneous i c).mul hq)]
    by_cases h : D = i
    · simp [h]
    · simp [h]
  conv_lhs => rw [← sum_homogeneousComponent (φ := c), Finset.sum_mul, map_sum]
  simp only [step, Finset.sum_ite_eq, Finset.mem_range]
  by_cases h : D < c.totalDegree + 1
  · rw [if_pos h]
  · rw [if_neg h, homogeneousComponent_eq_zero (n := D) (φ := c) (by omega), zero_mul]

lemma polynomial_condition_of_move (exists_subst_hom_preserving_constant : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws) (g : GL (Fin N) A) (I : Ideal (is_polynomial_map N A)) (hs : exists_nsmul_mem_lattice_span I = I)
    (hI : linear_form_gluing_mod_ideal I) : linear_form_gluing_mod_ideal (move g I) := by
  intro e gg hgg hcomp
  obtain ⟨y, hy⟩ : ∃ y : Fin N → is_polynomial_map N A, ∀ l, y l = SmoothHypersurfaces_1.subst g⁻¹.val (X l) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin N → is_polynomial_map N A, ∀ l, h l = SmoothHypersurfaces_1.subst g⁻¹.val (gg l) := ⟨_, fun _ => rfl⟩
  have hyh : ∀ l, (y l ^ e).IsHomogeneous e := fun l => by
    have := ((exists_subst_hom_preserving_constant N A (X l)).2.2.1 g⁻¹.val 1 (isHomogeneous_X (R := A) l)).pow e
    rw [hy l]
    simpa only [one_mul] using this
  have h_loc_12741 : ∀ l, (h l).IsHomogeneous (e + 1) := fun l => by
    rw [hh l]
    exact (exists_subst_hom_preserving_constant N A (gg l)).2.2.1 g⁻¹.val (e + 1) (hgg l)
  have h_loc_4533 : ∀ m, (X m : is_polynomial_map N A) = ∑ l, C (g.val m l) * y l := fun m => by
    simp only [hy]
    exact variable_eq_sum_inverse_subst exists_subst_hom_preserving_constant g m
  have nor_101 : ∀ l l', y l' ^ e * h l - y l ^ e * h l' ∈ I := fun l l' => by
    have := (mem_move_iff exists_subst_hom_preserving_constant g I _).1 (hcomp l l')
    simp only [hy, hh]
    simpa only [← sig_eq_substitution, map_sub, map_mul, map_pow] using this
  have hK : ∀ m, ∃ inverse_matrix_relations : ℕ, (X m : is_polynomial_map N A) ^ inverse_matrix_relations ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    obtain ⟨inverse_matrix_relations, h0⟩ := inv_product_pos_and_le_inv_mul_pow (Ideal.span (Set.range fun l => y l ^ e)) 1 y (fun l => C (g.val m l))
      (fun j => ⟨e, by rw [mul_one]; exact Ideal.subset_span ⟨j, rfl⟩⟩)
    exact ⟨inverse_matrix_relations, by rw [h_loc_4533 m]; simpa only [mul_one] using h0⟩
  choose inverse_matrix_relations h_loc_1940 using hK
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = e + ∑ m, inverse_matrix_relations m := ⟨_, rfl⟩
  have heE : e ≤ E := by omega
  have h_loc_3842 : ∀ m, (X m : is_polynomial_map N A) ^ E ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    have h1 : inverse_matrix_relations m ≤ E := by
      rw [hE]
      exact Nat.le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (inverse_matrix_relations i)) (Finset.mem_univ m))
        (Nat.le_add_left _ _)
    rw [← Nat.sub_add_cancel h1, pow_add]
    exact Ideal.mul_mem_left _ _ (h_loc_1940 m)
  choose c hc using fun m => (Submodule.mem_span_range_iff_exists_fun (R := is_polynomial_map N A)).1 (h_loc_3842 m)
  obtain ⟨c', h_loc_22046⟩ : ∃ c' : Fin N → Fin N → is_polynomial_map N A,
      ∀ m l, c' m l = homogeneousComponent (E - e) (c m l) := ⟨_, fun _ _ => rfl⟩
  have hc' : ∀ m, (X m : is_polynomial_map N A) ^ E = ∑ l, c' m l * y l ^ e := fun m => by
    have h1 := congrArg (fun p => homogeneousComponent E p) (hc m)
    try dsimp only at h1
    rw [homogeneousComponent_eq_self (isHomogeneous_X_pow (R := A) m E), map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    have key := homogeneous_component_rename_mul_pow (c m l) (y l ^ e) e (E - e) (hyh l)
    rw [Nat.sub_add_cancel heE] at key
    rw [smul_eq_mul, key, h_loc_22046]
  obtain ⟨G', hG'⟩ : ∃ G' : Fin N → is_polynomial_map N A, ∀ m, G' m = ∑ l, c' m l * h l := ⟨_, fun _ => rfl⟩
  have hG : ∀ m, (G' m).IsHomogeneous (E + 1) := fun m => by
    have := IsHomogeneous.sum Finset.univ (fun l => c' m l * h l) (E - e + (e + 1))
      (fun l _ => by rw [h_loc_22046]; exact (homogeneousComponent_isHomogeneous _ _).mul (h_loc_12741 l))
    rw [hG' m]
    rwa [show E - e + (e + 1) = E + 1 by omega] at this
  have hU : ∀ m l, ∑ l', c' m l' * (y l' ^ e * h l - y l ^ e * h l') =
      X m ^ E * h l - y l ^ e * G' m := by
    intro m l
    rw [hc' m, hG' m, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hUI : ∀ m l, X m ^ E * h l - y l ^ e * G' m ∈ I := fun m l => by
    rw [← hU m l]
    exact sum_mem fun l' _ => I.mul_mem_left _ (nor_101 l l')
  have compat : ∀ m m', X m' ^ E * G' m - X m ^ E * G' m' ∈ I := fun m m' => by
    have eq : X m' ^ E * G' m - X m ^ E * G' m' =
        ∑ l, c' m l * (X m' ^ E * h l - y l ^ e * G' m') := by
      rw [hc' m, hG' m, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sum_mem fun l _ => I.mul_mem_left _ (hUI m' l)
  obtain ⟨pair_eq_code_of_equality, eq_zero_of_rat_mul_integral, h_arg_12138⟩ := hI E G' hG compat
  have hl : ∀ l, h l - y l ^ e * pair_eq_code_of_equality ∈ I := fun l => by
    rw [← hs]
    show ∀ m, ∃ u : ℕ, X m ^ u * (h l - y l ^ e * pair_eq_code_of_equality) ∈ I
    intro m
    refine ⟨E, ?_⟩
    have eq : X m ^ E * (h l - y l ^ e * pair_eq_code_of_equality) =
        (X m ^ E * h l - y l ^ e * G' m) + y l ^ e * (G' m - X m ^ E * pair_eq_code_of_equality) := by ring
    rw [eq]
    exact I.add_mem (hUI m l) (I.mul_mem_left _ (h_arg_12138 m))
  refine ⟨SmoothHypersurfaces_1.subst g.val pair_eq_code_of_equality, (exists_subst_hom_preserving_constant N A pair_eq_code_of_equality).2.2.1 g.val 1 eq_zero_of_rat_mul_integral, fun l => ?_⟩
  have e1 : SmoothHypersurfaces_1.subst g⁻¹.val (gg l - X l ^ e * SmoothHypersurfaces_1.subst g.val pair_eq_code_of_equality) = h l - y l ^ e * pair_eq_code_of_equality := by
    rw [hh l, hy l]
    conv_rhs => rw [← subst_inv_subst exists_subst_hom_preserving_constant g pair_eq_code_of_equality]
    simp only [← sig_eq_substitution, map_sub, map_mul, map_pow]
  rw [mem_move_iff exists_subst_hom_preserving_constant, e1]
  exact hl l

end derivative_independence

theorem analytic_polynomial_of_valuation_extension : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws → polynomial_analytic_condition_1 := by
  intro exists_subst_hom_preserving_constant
  unfold polynomial_analytic_condition_1
  intro N A _ I g
  exact ⟨derivative_independence.move_one exists_subst_hom_preserving_constant I, fun f => derivative_independence.subst_mem_move_iff exists_subst_hom_preserving_constant g I f, fun h => derivative_independence.move_move_eq_move_mul exists_subst_hom_preserving_constant g h I,
    derivative_independence.lattice_multiple_commutes_with_move exists_subst_hom_preserving_constant g I, fun J G => derivative_independence.gen_subst_eq_move g G, fun B _ ψ => derivative_independence.map_move_ideal exists_subst_hom_preserving_constant g I ψ,
    fun k _ φ x => ⟨derivative_independence.evaluation_move_iff exists_subst_hom_preserving_constant g I φ x, fun w => derivative_independence.mem_tangent_move_iff exists_subst_hom_preserving_constant g I φ x w⟩,
    derivative_independence.direction_condition_of_move exists_subst_hom_preserving_constant g I, fun hs hI => derivative_independence.polynomial_condition_of_move exists_subst_hom_preserving_constant g I hs hI⟩

end ProjectiveVarieties_1
