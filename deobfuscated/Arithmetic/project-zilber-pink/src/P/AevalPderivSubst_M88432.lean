import P.UniformArithmeticBounds_M71333
import P.EffectiveFormBoundMono_M12659

noncomputable section
namespace w_arith.FieldPointFunctor
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open MvPolynomial NumberField AbcStatement_1 Height w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.PolynomialDegree_8
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)
open w_arith.RelativeForm_1 (EtaleSolution augmented_coordinate_pair_condition height_1)
variable {F : Type} [Field F]

private def place_degree_bound {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def integer_polynomial_with_function_indices (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (place_degree_bound E) 1)

private theorem sum_monomials_eq_self {s g : ℕ} (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    ∑ E : Fin s → Fin (g + 1), monomial (place_degree_bound E) (P.coeff (place_degree_bound E)) = P := by
  classical
  have hinj : Function.Injective (place_degree_bound (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [place_degree_bound] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [place_degree_bound]⟩
  · simp [notMem_support_iff.1 hd]

private theorem sum_coeff_monomial_eq_rename {γ σ : Type} {s g : ℕ} (c : γ → F) (e : Fin s → σ)
    (P : MvPolynomial (Fin s) F) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (place_degree_bound E)) (integer_polynomial_with_function_indices γ e g) = rename e P := by
  conv_rhs => rw [← sum_monomials_eq_self P hP]
  simp only [subst, integer_polynomial_with_function_indices, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl, Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem rename_polynomial_pair_eval {α β R : Type} [CommRing R] {f : α → β} (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (polynomial_pair_eval ℓ P) = polynomial_pair_eval (ℓ.map f) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [iterated_pderiv_cons_1, List.map_cons, iterated_pderiv_cons_1, ← ih, pderiv_rename hf]

private theorem auxiliary_polynomial_total_degree_le {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (integer_polynomial_with_function_indices γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (place_degree_bound E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [place_degree_bound] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem polynomial_absolute_size_le_pow {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    mvp_100 (integer_polynomial_with_function_indices γ e g) ≤ (g + 1) ^ s := by
  calc _ ≤ ∑ h_arg_14822 : Fin s → Fin (g + 1), 1 :=
        (sum_101 _ _).trans (Finset.sum_le_sum fun E _ => by
          rw [rename_monomial, X, monomial_mul_monomial, one_mul, absolute_size_monomial_one])
    _ = (g + 1) ^ s := by simp

private theorem power_growth_le_of_generator_step {a : ℕ} {G G' : ℕ → ℕ} (hG : SiegelGeneratorStep a G G') (g : ℕ) : power_growth_bound a g ≤ G' g := by
  have homogeneous_component_eq_self_1 : ∀ b, b ≤ G b := fun b =>
    ((by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)).trans (hG.1.2 b)
  have exists_strip_exp_power : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => by rw [Function.iterate_succ_apply]; exact (homogeneous_component_eq_self_1 b).trans (ih _)
  calc power_growth_bound a g ≤ G g := hG.1.2 g
    _ ≤ G^[8] (G g) := exists_strip_exp_power 8 _
    _ = G^[9] g := (Function.iterate_succ_apply G 8 g).symm
    _ ≤ G' g := hG.2 g

private theorem parameter_sum_le_power_growth {a g s : ℕ} (hs : s ≤ a) :
    g + (g + 1) ^ s + (s * g + 1) * (g + 1) ≤ power_growth_bound a g := by
  show _ ≤ (a + g + 2) ^ (a + 10) ^ 2
  set m := a + g + 2 with hm
  have h1 : (g + 1) ^ s ≤ m ^ (a + 3) :=
    ((Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) hs)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ 3 := by
    have h : s * g + 1 ≤ m * m := by nlinarith
    calc (s * g + 1) * (g + 1) ≤ (m * m) * m := Nat.mul_le_mul h (by omega)
      _ = m ^ 3 := by ring
  have h3 : m ^ 3 ≤ m ^ (a + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : g ≤ m ^ (a + 3) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  calc _ ≤ 4 * m ^ (a + 3) := by omega
    _ ≤ m ^ 2 * m ^ (a + 3) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = m ^ (a + 5) := by ring
    _ ≤ m ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by nlinarith)

private theorem ht_nonneg_5 [NumberField F] (q : F) : 0 ≤ ht q :=
  div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)

private theorem eval_nested_rename_inl_1 {γ δ ι S : Type} [CommRing S] (c : γ → S) (d : δ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial (Sum.elim c d) x (rename (Sum.map Sum.inl id) P) = eval_nested_mv_polynomial c x P := by
  simp only [eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext k
  rcases k with k | k <;> rfl

private theorem subst_rename_inl {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) = subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem pderiv_rename_sum_inr {γ δ ι : Type} (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (Sum.inr l) (rename (Sum.map (Sum.inl : γ → γ ⊕ δ) id) P) =
      rename (Sum.map Sum.inl id) (pderiv (Sum.inr l) P) :=
  pderiv_rename (Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩) (Sum.inr l) P

private theorem aeval_pderiv_subst {γ σ : Type} (c : γ → F) (t : σ → F) (l : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (pderiv l (subst c P)) = eval_nested_mv_polynomial c t (pderiv (Sum.inr l) P) := by
  show aeval t (pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P)) = _
  rw [← pderiv_specialize, aeval_partial_specialization_1, aeval_def, algebraMap_int_eq]
  rfl

private theorem weighted_sum_sub_smul {ι κ : Type} [Fintype ι] (w : ι → F) (u v : κ → F) (t : F) (f : ι → κ) :
    ∑ l, w l * (u - t • v) (f l) = ∑ l, w l * u (f l) - t * ∑ l, w l * v (f l) := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem etale_solution_transfer_1 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 h_loc_4366 : PointedFieldExtension σ r}
    {c₀ : 𝓛.γ → F} {c' : h_loc_4366.γ → F}
    {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (h_loc_14065 : EtaleSolution 𝓛 c₀ x V A) (j₀ : Fin 𝓛.s) (index : Fin h_loc_4366.s → Fin 𝓛.s) (h_inj_35 : Function.Injective index)
    (eva_108 : ∀ k, index k ≠ j₀) (he : ∀ k, h_loc_4366.e k = 𝓛.e (index k)) (hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k)
    (house_zero_2 : ∀ i, eval_nested_mv_polynomial c' x (h_loc_4366.ρ i) = eval_nested_mv_polynomial c₀ x (𝓛.ρ i))
    (h_loc_8774 : (fun i => subst c' (h_loc_4366.ρ i)) = fun i => subst c₀ (𝓛.ρ i))
    (htan : ∀ v, augmented_coordinate_pair_condition h_loc_4366 c' x v ↔ augmented_coordinate_pair_condition 𝓛 c₀ x v)
    (h_loc_11860 : polynomial_coordinate_family_condition (Finset.univ.map h_loc_4366.e) (fun i => subst c' (h_loc_4366.R i)) (x ∘ Sum.inl))
    (height_bihomogeneous_le : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, eval_nested_mv_polynomial c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (h_loc_4366.R i)) =
      eval_nested_mv_polynomial c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i))) :
    ∃ A', EtaleSolution h_loc_4366 c' x V A' := by
  classical
  set L : (σ ⊕ Fin r → F) → F := fun v =>
    ∑ l, eval_nested_mv_polynomial c' (x ∘ Sum.inl) (pderiv (Sum.inr l) (h_loc_4366.R (𝓛.e j₀))) * v (Sum.inl l)
  have hout : ∀ i, i ∉ Finset.univ.map h_loc_4366.e → i ≠ 𝓛.e j₀ → i ∉ Finset.univ.map 𝓛.e := by
    intro i hi hij hi'
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi'
    obtain ⟨k', rfl⟩ := hcover k fun h => hij (h ▸ rfl)
    exact hi (Finset.mem_map.2 ⟨k', Finset.mem_univ _, he k'⟩)
  have hL : L (A j₀) ≠ 0 := by
    intro h0
    have wed_100 := h_loc_11860.2 (fun l => A j₀ (Sum.inl l)) (fun l hl => ?_) (fun i hi => ?_)
    · have h1 := congrFun wed_100 (𝓛.e j₀)
      simp [h_loc_14065.exists_log_in_span] at h1
    · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hl
      rw [he, h_loc_14065.exists_log_in_span]
      simp [Ne.symm (eva_108 k)]
    · simp only [aeval_pderiv_subst]
      by_cases hij : i = 𝓛.e j₀
      · subst hij
        rw [← h0]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · simp only [height_bihomogeneous_le i hij]
        rw [← (h_loc_14065.sequence_conditions j₀).2 i (hout i hi hij)]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨fun k => A (index k) - (L (A (index k)) / L (A j₀)) • A j₀,
    ⟨h_loc_14065.ne_zero, fun i => (house_zero_2 i).trans (h_loc_14065.zero i), by rw [h_loc_8774]; exact h_loc_14065.jacobian_ne_zero, h_loc_11860,
      h_loc_14065.dual, fun i => (htan _).2 (h_loc_14065.tangent i), fun i k => ?_, fun k => ⟨(htan _).2 fun i => ?_, fun i hi => ?_⟩⟩⟩
  · simp [he, h_loc_14065.exists_log_in_span, h_inj_35.eq_iff, (eva_108 k).symm]
  · have h := weighted_sum_sub_smul (fun l => eval_nested_mv_polynomial c₀ x (pderiv (Sum.inr l) (𝓛.ρ i))) (A (index k)) (A j₀)
      (L (A (index k)) / L (A j₀)) id
    simp only [id] at h
    rw [h, (h_loc_14065.sequence_conditions _).1 i, (h_loc_14065.sequence_conditions j₀).1 i, mul_zero, sub_zero]
  · by_cases hij : i = 𝓛.e j₀
    · subst hij
      rw [weighted_sum_sub_smul]
      change L (A (index k)) - L (A (index k)) / L (A j₀) * L (A j₀) = 0
      rw [div_mul_cancel₀ _ hL, sub_self]
    · simp only [height_bihomogeneous_le i hij]
      rw [weighted_sum_sub_smul, (h_loc_14065.sequence_conditions _).2 i (hout i hi hij), (h_loc_14065.sequence_conditions j₀).2 i (hout i hi hij),
        mul_zero, sub_zero]

theorem number_field_polynomial_descent_2 : polynomial_condition_of_siegel_step := by
  intro cut a G G' hG F _ _ σ _ _ r g 𝓛 c₀ x V A h hσ hS h_loc_14065 hrel
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_10253, h_arg_9240, h_loc_9833⟩ := hrel
  have hN := power_growth_le_of_generator_step hG g
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rw [Fintype.card_fin] at this
    exact this.trans hσ
  have log_height_le_of_size_bound := parameter_sum_le_power_growth (g := g) hsa
  have h0 : 0 ≤ h := (ht_nonneg_5 _).trans (h_arg_9240 0)
  let toT : Fin 𝓛.s → Finset.univ.map 𝓛.e := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have h_inj_38 : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, h_loc_11894⟩ := cut σ F F (Finset.univ.map 𝓛.e) (fun i => subst c₀ (𝓛.R i)) (x ∘ Sum.inl)
    (rename toT H) h_loc_14065.etale
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => h_ne_zero_173 (rename_injective _ h_inj_38 (by rw [h', map_zero])))
    (by rw [aeval_rename]; exact h_loc_9833)
  obtain ⟨j₀, -, degree_budget⟩ := Finset.mem_map.1 j.2
  rw [← degree_budget] at h_loc_11894
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans h_loc_10253)
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun k => (J.equivFin.symm k : Fin 𝓛.s)
  have h_inj_35 : Function.Injective index := fun k k' hk => J.equivFin.symm.injective (Subtype.ext hk)
  have eva_108 : ∀ k, index k ≠ j₀ := fun k => (Finset.mem_erase.1 (J.equivFin.symm k).2).1
  have hcover : ∀ k, k ≠ j₀ → ∃ k', index k' = k := fun k hk =>
    ⟨J.equivFin ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → F := Sum.elim c₀ fun E => H.coeff (place_degree_bound E)
  let D := polynomial_pair_eval ((ℓ.map Subtype.val).map Sum.inr) (integer_polynomial_with_function_indices 𝓛.γ 𝓛.e g)
  let h_loc_4366 : PointedFieldExtension σ r :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := 0
      s := J.card
      e := ⟨fun k => 𝓛.e (index k), 𝓛.e.injective.comp h_inj_35⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => rename (Sum.map Sum.inl id) (𝓛.ρ i) }
  let c₁ : h_loc_4366.γ → F := c'
  have is_unit_of_matrix_base_change : Finset.univ.map h_loc_4366.e = (Finset.univ.map 𝓛.e).erase (𝓛.e j₀) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨fun h' => eva_108 k (𝓛.e.injective h'), index k, rfl⟩
    · rintro ⟨hy, k, rfl⟩
      obtain ⟨k', hk'⟩ := hcover k fun h' => hy (h' ▸ rfl)
      exact ⟨k', show 𝓛.e (index k') = 𝓛.e k by rw [hk']⟩
  have hR : (fun i => subst c₁ (h_loc_4366.R i)) = Function.update (fun i => subst c₀ (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D (𝓛.e j₀)) = _
      rw [Function.update_self]
      show aeval (Sum.elim (fun k => C (c' k)) X) (polynomial_pair_eval ((ℓ.map Subtype.val).map Sum.inr)
        (integer_polynomial_with_function_indices 𝓛.γ 𝓛.e g)) = rename Subtype.val (polynomial_pair_eval ℓ (rename toT H))
      rw [pair_eval_specialization, rename_polynomial_pair_eval Subtype.val_injective, rename_rename]
      exact congrArg _ (sum_coeff_monomial_eq_rename c₀ 𝓛.e H h_loc_10253)
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, subst_rename_inl]
  have house_zero_2 : ∀ i, eval_nested_mv_polynomial c₁ x (h_loc_4366.ρ i) = eval_nested_mv_polynomial c₀ x (𝓛.ρ i) := fun i => by
    show eval_nested_mv_polynomial c' x (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
    simp only [c', eval_nested_rename_inl_1]
  have h_loc_8774 : (fun i => subst c₁ (h_loc_4366.ρ i)) = fun i => subst c₀ (𝓛.ρ i) :=
    funext fun i => by
      show subst c' (rename (Sum.map Sum.inl id) (𝓛.ρ i)) = _
      simp only [c', subst_rename_inl]
  have htan : ∀ v, augmented_coordinate_pair_condition h_loc_4366 c₁ x v ↔ augmented_coordinate_pair_condition 𝓛 c₀ x v := fun v => by
    unfold augmented_coordinate_pair_condition
    refine forall_congr' fun i => ?_
    show ∑ l, eval_nested_mv_polynomial c' x (pderiv (Sum.inr l) (rename (Sum.map Sum.inl id) (𝓛.ρ i))) * v l = 0 ↔ _
    simp only [c', pderiv_rename_sum_inr, eval_nested_rename_inl_1]
  have h_loc_11860 : polynomial_coordinate_family_condition (Finset.univ.map h_loc_4366.e) (fun i => subst c₁ (h_loc_4366.R i)) (x ∘ Sum.inl) := by
    rw [is_unit_of_matrix_base_change, hR]; exact h_loc_11894
  have height_bihomogeneous_le : ∀ i, i ≠ 𝓛.e j₀ → ∀ l, eval_nested_mv_polynomial c₁ (x ∘ Sum.inl) (pderiv (Sum.inr l) (h_loc_4366.R i)) =
      eval_nested_mv_polynomial c₀ (x ∘ Sum.inl) (pderiv (Sum.inr l) (𝓛.R i)) := fun i hi l => by
    show eval_nested_mv_polynomial c' _ (pderiv _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)) = _
    rw [Function.update_of_ne hi, pderiv_rename_sum_inr, eval_nested_rename_inl_1]
  obtain ⟨A', hA'⟩ := etale_solution_transfer_1 (h_loc_4366 := h_loc_4366) h_loc_14065 j₀ index h_inj_35 eva_108 (fun k => rfl) hcover house_zero_2 h_loc_8774 htan h_loc_11860 height_bihomogeneous_le
  have hB : Bounded_1 ((g + 1) ^ 𝓛.s + (𝓛.s * g + 1)) (integer_polynomial_with_function_indices 𝓛.γ 𝓛.e g) :=
    ⟨(auxiliary_polynomial_total_degree_le _).trans (Nat.le_add_left _ _),
      (polynomial_absolute_size_le_pow _).trans ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))⟩
  have hinj : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) (id : σ → σ)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have h_inj_67 : Function.Injective (Sum.map (Sum.inl : 𝓛.γ → 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)))
      (id : σ ⊕ Fin r → σ ⊕ Fin r)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Function.injective_id⟩
  have h_loc_11898 : g ≤ G' g := by omega
  refine ⟨h_loc_4366, c₁, A', ⟨?_, fun i => ?_, fun i => ?_⟩, hA', ?_, ?_, fun i f hf => ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ G' g
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have := hS.1
    omega
  · show Bounded_1 (G' g) (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      refine effective_form_bound_mono ?_ (bounded_pair_eval hB (auxiliary_polynomial_total_degree_le _) _)
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + (𝓛.s * g + 1) * ℓ.length ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact (bounded_rename_iff hinj).2 (effective_form_bound_mono h_loc_11898 (hS.2.1 i))
  · exact (bounded_rename_iff h_inj_67).2 (effective_form_bound_mono h_loc_11898 (hS.2.2 i))
  · show J.card < 𝓛.s
    have := Finset.card_erase_lt_of_mem (Finset.mem_univ j₀)
    rwa [Finset.card_univ, Fintype.card_fin] at this
  · show 1 + ∑ k, ht (c' k) ≤ 1 + ∑ k, ht (c₀ k) + G' g * h
    rw [Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (place_degree_bound E)) ≤ ((g + 1) ^ 𝓛.s : ℕ) * h := by
      refine (Finset.sum_le_sum fun E _ => h_arg_9240 _).trans ?_
      simp
    have h2 : (((g + 1) ^ 𝓛.s : ℕ) : ℝ) * h ≤ G' g * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : (g + 1) ^ 𝓛.s ≤ G' g)) h0
    linarith
  · show rename (Sum.map Sum.inl id) (𝓛.ρ i) = _
    rw [hf, rename_rename]
    rfl

end w_arith.FieldPointFunctor
