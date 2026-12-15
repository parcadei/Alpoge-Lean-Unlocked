import P.AbelianEmbeddingCondition_M15994

open is_dependent_over_set PlaneCurveParametrizationData finite_place_sum.ControlledFiberMap Matrix Module
noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace period_lattice_equivalence_exists

variable {m : ℕ}

theorem period_matrix_mul_reindexed_pair (τ : Matrix (Fin m) (Fin m) ℂ) (a : auxiliary_index_type (Fin m)) :
    ComplexArithmetic.K.eve_101 τ (chain_of_injective_reindexing a) = τ *ᵥ (fun i => (a.1 i : ℂ)) + fun i => (a.2 i : ℂ) := by
  show τ *ᵥ (fun i => ((a.1 i : ℝ) : ℂ)) + (fun i => ((a.2 i : ℝ) : ℂ)) = _
  simp only [Complex.ofReal_ratCast]

def cast_rational_coordinates (τ : Matrix (Fin m) (Fin m) ℂ) : auxiliary_index_type (Fin m) →+ (Fin m → ℂ) :=
  AddMonoidHom.mk' (fun a => ComplexArithmetic.K.eve_101 τ (chain_of_injective_reindexing a)) fun a b => by
    have h : ∀ u v : Fin m → ℚ, (fun i => ((u + v) i : ℂ)) = (fun i => (u i : ℂ)) + fun i => (v i : ℂ) :=
      fun u v => funext fun i => by simp
    rw [period_matrix_mul_reindexed_pair, period_matrix_mul_reindexed_pair, period_matrix_mul_reindexed_pair, Prod.fst_add, Prod.snd_add, h, h, mulVec_add]
    abel

theorem cast_rational_coordinates_eq (τ : Matrix (Fin m) (Fin m) ℂ) (a : auxiliary_index_type (Fin m)) :
    cast_rational_coordinates τ a = ComplexArithmetic.K.eve_101 τ (chain_of_injective_reindexing a) := rfl

theorem scale_estimate_eq_cast_coordinates (τ : Matrix (Fin m) (Fin m) ℂ) (q : Fin m ⊕ Fin m → ℚ) :
    Dual.eve_101 τ q = cast_rational_coordinates τ (q ∘ Sum.inl, q ∘ Sum.inr) := by
  rw [cast_rational_coordinates_eq, period_matrix_mul_reindexed_pair]
  ext i
  simp [Dual.eve_101, fromCols_mulVec, Function.comp_def]

theorem dual_sum_eq_cast_coordinates (τ : Matrix (Fin m) (Fin m) ℂ) (b : auxiliary_index_type (Fin m)) :
    Dual.eve_101 τ (Sum.elim b.1 b.2) = cast_rational_coordinates τ b := by
  rw [scale_estimate_eq_cast_coordinates, Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem conjugate_dual_criterion_eq_scalar (l q : Fin m ⊕ Fin m → ℚ) :
    conjugate_dual_list_criterion l q = auxiliary_polynomial_substitution_1 (l ∘ Sum.inl, l ∘ Sum.inr) (q ∘ Sum.inl, q ∘ Sum.inr) := by
  simp [conjugate_dual_list_criterion, auxiliary_polynomial_substitution_1, dotProduct, Finset.sum_sub_distrib]

theorem auxiliary_substitution_skew (a b : auxiliary_index_type (Fin m)) : auxiliary_polynomial_substitution_1 a b = -auxiliary_polynomial_substitution_1 b a := by
  unfold auxiliary_polynomial_substitution_1
  rw [dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem flat_frame_rational_coordinates {τ : Matrix (Fin m) (Fin m) ℂ} {b : auxiliary_index_type (Fin m)} (h : b ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _) :
    FlatGradedFrame τ 1 (cast_rational_coordinates τ b) := by
  obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_prod.1 h
  choose k₁ e₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₁ i trivial)
  choose k₂ e₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 ((AddSubgroup.mem_pi _).1 h₂ i trivial)
  refine ⟨Sum.elim k₁ k₂, ?_⟩
  rw [scale_estimate_eq_cast_coordinates]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp [← e₁ i]
  · simp [← e₂ i]

theorem exists_rational_coordinate_cast {τ : Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ} (h : FlatGradedFrame τ 1 z) :
    ∃ b ∈ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin m), z = cast_rational_coordinates τ b := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨(fun i => (k (.inl i) : ℚ), fun i => (k (.inr i) : ℚ)),
    AddSubgroup.mem_prod.2 ⟨(AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inl i), by simp⟩, (AddSubgroup.mem_pi _).2 fun i _ => AddSubgroup.mem_zmultiples_iff.2
      ⟨k (.inr i), by simp⟩⟩, ?_⟩
  rw [scale_estimate_eq_cast_coordinates]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp

def finite_polynomial_system_estimate {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) :
    Bool × Fin 4 → E := fun p =>
  cond p.1 (x (p.2.castAdd 4)) (x (p.2.natAdd 4) - ∑ j, a p.2 j • x (j.castAdd 4))

theorem map_coordinate_reindex {E F : Type} [AddCommGroup E] [AddCommGroup F] (f : E →+ F)
    (a : Matrix (Fin 4) (Fin 4) ℤ) (x : Fin 8 → E) (p : Bool × Fin 4) :
    f (finite_polynomial_system_estimate a x p) = finite_polynomial_system_estimate a (fun k => f (x k)) p := by
  obtain ⟨_ | _, i⟩ := p <;> simp [finite_polynomial_system_estimate, map_sub, map_sum, map_zsmul]

theorem polynomial_estimate_add_cases {E : Type} [AddCommGroup E] (a : Matrix (Fin 4) (Fin 4) ℤ)
    (y : Bool × Fin 4 → E) : finite_polynomial_system_estimate a (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j)) = y := by
  refine funext fun p => ?_
  obtain ⟨_ | _, i⟩ := p <;>
    simp only [finite_polynomial_system_estimate, cond_true, cond_false, Fin.addCases_left, Fin.addCases_right, add_sub_cancel_right]

end period_lattice_equivalence_exists

open period_lattice_equivalence_exists in
theorem vector_covector_operator : period_lattice_equivalence_exists := by
  intro g l Ω W L φ Λ h_loc_6254 _ iso exists_theta_mem_mul_with_smul_identity ⟨a, sh⟩ hΛ hL
  choose N hN using fun k => iso.lin k
  let Ψ : (Fin (8 * g) → ℂ) →ₗ[ℂ] Bool × Fin 4 → Fin g → ℂ :=
    LinearMap.pi fun p => cond p.1 (N (p.2.castAdd 4)).mulVecLin
      ((N (p.2.natAdd 4)).mulVecLin - ∑ j, (a p.2 j : ℂ) • (N (j.castAdd 4)).mulVecLin)
  have h_loc_22169 : ∀ w, Ψ w = finite_polynomial_system_estimate a fun k => N k *ᵥ w := fun w => by
    refine funext fun p => ?_
    obtain ⟨_ | _, i⟩ := p <;> simp [Ψ, finite_polynomial_system_estimate, LinearMap.sum_apply, Int.cast_smul_eq_zsmul]
  have hΨ : ∀ b, Ψ (cast_rational_coordinates W b) = fun p => cast_rational_coordinates Ω (finite_polynomial_system_estimate a (fun k => φ k b) p) := fun b => by
    refine funext fun p => ?_
    rw [h_loc_22169, map_coordinate_reindex]
    exact congrArg (fun x => finite_polynomial_system_estimate a x p) (funext fun k => (hN k b).symm)
  have exists_strip_exp_power : ∀ y : Bool × Fin 4 → auxiliary_index_type (Fin g), ∃ b, finite_polynomial_system_estimate a (fun k => φ k b) = y := fun y => by
    obtain ⟨b, hb⟩ := exists_theta_mem_mul_with_smul_identity (Fin.addCases (m := 4) (n := 4) (fun i => y (true, i))
      fun i => y (false, i) + ∑ j, a i j • y (true, j))
    exact ⟨b, (congrArg (finite_polynomial_system_estimate a) (funext hb)).trans (polynomial_estimate_add_cases a y)⟩
  obtain ⟨P, hP⟩ := ComplexArithmetic.K.Adj_101.exists_continuous_linear_equiv_uniformization h_loc_6254
  have dense : DenseRange fun y : Bool × Fin 4 → auxiliary_index_type (Fin g) => fun p => cast_rational_coordinates Ω (y p) := by
    have hd : DenseRange (cast_rational_coordinates Ω) := by
      have : ⇑(cast_rational_coordinates Ω) = P ∘ chain_of_injective_reindexing := funext fun b => (congrFun hP (chain_of_injective_reindexing b)).symm
      rw [this]
      exact P.surjective.denseRange.comp dense_range_reindexing P.continuous
    exact DenseRange.piMap (ι := Bool × Fin 4) fun _ => hd
  have lie_bracket_intertwining : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    refine closure_minimal ?_ (LinearMap.range Ψ).closed_of_finiteDimensional (dense z)
    rintro _ ⟨y, rfl⟩
    obtain ⟨b, rfl⟩ := exists_strip_exp_power y
    exact LinearMap.mem_range.2 ⟨_, hΨ b⟩
  have inj : Function.Injective Ψ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype]; try ring)).2 lie_bracket_intertwining
  let e := LinearEquiv.ofBijective Ψ ⟨inj, lie_bracket_intertwining⟩
  have he : ∀ w, e w = Ψ w := fun _ => rfl
  let T := e.symm
  have hT : ∀ z, Ψ (T z) = z := fun z => by
    rw [← he]
    exact e.apply_symm_apply z
  have hT' : ∀ w, T (Ψ w) = w := fun w => by
    rw [← he]
    exact e.symm_apply_apply w
  have h_mem_2461 : ∀ b ∈ L, cast_rational_coordinates Ω b ∈ Λ := fun b h => by
    rw [← dual_sum_eq_cast_coordinates]
    exact (hL b).2 h
  have h_exists_112 : ∀ z ∈ Λ, ∃ r ∈ L, z = cast_rational_coordinates Ω r := fun z h => by
    obtain ⟨r, -, rfl⟩ := exists_rational_coordinate_cast (hΛ z h)
    refine ⟨r, (hL r).1 ?_, rfl⟩
    rw [dual_sum_eq_cast_coordinates]
    exact h
  have dual : ∀ c, IsTraceDualFrame L c → derivation_coordinate_condition Ω Λ (cast_rational_coordinates Ω c) := fun c h => by
    refine ⟨Sum.elim c.1 c.2, (dual_sum_eq_cast_coordinates Ω c).symm, fun l o => ?_⟩
    have mem : (l ∘ Sum.inl, l ∘ Sum.inr) ∈ L := (hL _).1 (by
      show Dual.eve_101 Ω (Sum.elim (l ∘ Sum.inl) (l ∘ Sum.inr)) ∈ Λ
      rwa [Sum.elim_comp_inl_inr])
    obtain ⟨k, hk⟩ := h _ mem
    refine ⟨-k, ?_⟩
    rw [conjugate_dual_criterion_eq_scalar, Sum.elim_comp_inl, Sum.elim_comp_inr, auxiliary_substitution_skew, Prod.mk.eta, hk, Int.cast_neg]
  have du : ∀ q, (∀ l, Dual.eve_101 Ω l ∈ Λ → ∃ k : ℤ, conjugate_dual_list_criterion l q = k) →
      IsTraceDualFrame L (q ∘ Sum.inl, q ∘ Sum.inr) := fun q h => by
    intro b mem
    obtain ⟨k, hk⟩ := h (Sum.elim b.1 b.2) ((hL b).2 mem)
    rw [conjugate_dual_criterion_eq_scalar, Sum.elim_comp_inl, Sum.elim_comp_inr, Prod.mk.eta] at hk
    exact ⟨-k, by rw [auxiliary_substitution_skew, hk, Int.cast_neg]⟩
  refine ⟨T, fun z => ⟨fun hz j => ?_, fun hz => ?_⟩⟩
  · obtain ⟨b, hb, e⟩ := exists_rational_coordinate_cast hz
    have s := (sh b).1 hb j
    have hz' : z = Ψ (cast_rational_coordinates W b) := by rw [← e, hT]
    rw [hz', hΨ]
    exact ⟨h_mem_2461 _ s.2, dual _ s.1⟩
  · choose r hr eval_append_rename_right using fun j => h_exists_112 _ (hz j).1
    have hd : ∀ j, ∃ q, z (true, j) = Dual.eve_101 Ω q ∧
        ∀ l, Dual.eve_101 Ω l ∈ Λ → ∃ k : ℤ, conjugate_dual_list_criterion l q = k := fun j => (hz j).2
    choose q eq' hq using hd
    obtain ⟨b, hb⟩ := exists_strip_exp_power fun p => cond p.1 (q p.2 ∘ Sum.inl, q p.2 ∘ Sum.inr) (r p.2)
    have e : T z = cast_rational_coordinates W b := by
      have : z = Ψ (cast_rational_coordinates W b) := by
        rw [hΨ, hb]
        refine funext fun p => ?_
        obtain ⟨_ | _, j⟩ := p
        · exact eval_append_rename_right j
        · exact (eq' j).trans (scale_estimate_eq_cast_coordinates Ω (q j))
      rw [this, hT']
    rw [e]
    refine flat_frame_rational_coordinates ((sh b).2 fun j => ?_)
    have h₁ := congrFun hb (true, j)
    have h₂ := congrFun hb (false, j)
    simp only [finite_polynomial_system_estimate, cond_true, cond_false] at h₁ h₂
    rw [h₁, h₂]
    exact ⟨du _ (hq j), hr j⟩

end w_arith.AbelianHeights_1.Dual
