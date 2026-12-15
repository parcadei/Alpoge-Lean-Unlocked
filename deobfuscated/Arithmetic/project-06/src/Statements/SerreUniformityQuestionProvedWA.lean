import Statements.SerreUniformityQuestion
import P.ExistsUniformEventualBound_M38520

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SerreUniformityQuestionProofWA.definitions_eq_2 :
    @SerreUniformityQuestion.GaloisImages.Points = @_root_.GaloisImages_1.FieldPointFunctor ∧
    @SerreUniformityQuestion.GaloisImages.arithmeticAction = @_root_.GaloisImages_1.arithmeticAction_1 ∧
    @SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication = @_root_.GaloisImages_1.WithoutComplexMultiplication_1 ∧
    @SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear = @_root_.GaloisImages_1.ContainsSpecialLinear_1 ∧
    @SerreUniformityQuestion.GaloisImages.Full = @_root_.GaloisImages_1.Full_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem SerreUniformityQuestionProofWA.sta_101 (c : ℕ) (h : _root_.GaloisImages_1.Uniform_1 c) : SerreUniformityQuestion.LargeImageAbove c =
    (type_of% fun F i j W k hW p hp => (@h F i j W k hW p hp).1) := rfl

theorem SerreUniformityQuestionProofWA.cut (c : ℕ) (h : _root_.GaloisImages_1.Uniform_1 c) : SerreUniformityQuestion.LargeImageAbove c :=
  fun F i j W k hW p hp => (@h F i j W k hW p hp).1

theorem SerreUniformityQuestionProofWA.statement_proved_2 : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) := SerreUniformityQuestionProofWA.cut _ PrimeValuations.exists_uniform_eventual_bound
