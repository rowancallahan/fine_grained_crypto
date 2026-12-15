import OAIMin.LinearAlgebra.MatrixExponent.Assembly.PayloadProgram
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Volumes
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Fragments
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Boundary
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.History.BoardPush
import OAIMin.LinearAlgebra.MatrixExponent.Assembly.Serial
import OAIMin.LinearAlgebra.MatrixExponent.Routing.Control.Keys

/-! The cost of packing host records is linear in the transported width. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
open Coloring
open Transcript

def cost (m k m' k' p w v c c' : ℕ) :=
  50000 * (k + k' + 2) * (c + c' + (2 ^ m + 2 ^ m') * (v + (101 + m + m' + w + k') ^ 60) + 2 ^ (m + p) * (m' + p))

variable {m V k m' V' k' p w n v c c' : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end

/-! # Correctness criteria on logical host records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script

open Coloring
open scoped Classical
variable {m V k m' V' k' d p w n : ℕ}
variable {x : Payload m V k}
variable {y : Payload m' V' k'}
variable {M : Traffic x y d}
variable {hd : d ≤ 2 ^ p}
variable {q : (Script m m' p w n).obj}

end OAI.LinearAlgebra.MatrixExponent.Assembly.Payload.Script
end

/-! The positive spans of each contact partition its channel positions. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open Finset

variable {w p n : ℕ}
variable (x : (Input w p n).obj)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Local bank conditions for one side of a payload transfer. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan

open Coloring
open Finset
variable {E : Type}
variable {m V k d p w n : ℕ}

namespace Hit
variable {x : (Input w p n).obj}
variable {c : B p}
variable {t z z' : ℕ}

end Hit

namespace Side

variable {u : Payload m V k}
variable {hd : d ≤ 2 ^ p}
variable {place : E ↪ B m × Fin d}
variable {x : Rows m w p n}
variable (h : Side u hd place x)

end Side
end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Pairing spans by order gives the same offsets at both ends. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open Finset

variable {w p n : ℕ}
variable (x : (Input w p n).obj)

variable {E : Type}
variable {m V k m' V' k' d : ℕ}

variable {hd : d ≤ 2 ^ p}
variable {src : E ↪ B m × Fin d}
variable {dst : E ↪ B m' × Fin d}
variable {x : Rows m w p n}
variable {y : Rows m' w p n}
variable {u : Payload m V k}
variable {v : Payload m' V' k'}
variable (hx : Side u hd src x)
variable (hy : Side v hd dst y)
variable (h : Match hd src dst x y)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! Construct actual payload transfers from matched local span lists. -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring

variable {E : Type}
variable {w p n m V k m' V' k' d : ℕ}
variable {hd : d ≤ 2 ^ p}
variable {src : E ↪ B m × Fin d}
variable {dst : E ↪ B m' × Fin d}
variable {x : Rows m w p n}
variable {y : Rows m' w p n}
variable {u : Payload m V k}
variable {v : Payload m' V' k'}
variable (hx : Side u hd src x)
variable (hy : Side v hd dst y)
variable (h : Match hd src dst x y)
variable (hc : Covers v y)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Verifying a command against the two named exterior boundaries -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S U : Scheme F}
variable {x : S.format.obj}
variable {y : U.format.obj}
variable {a b : Wire}
variable {G H : Diagram F a b}
variable (p : S.Presentation x G)
variable (q : U.Presentation y H)
variable {V k V' k' : ℕ}
variable (hx : S.Fits x V k)
variable (hy : U.Fits y V' k')

variable {l w n : ℕ}
variable (cmd : (Payload.Script S.m U.m l w n).obj)

variable {p q hx hy cmd}
local notation "Z" => PeerLayout.S S.m V k U.m V' k' (2 ^ l)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

/-! # Compiling endpoint words for a fixed list of payload contacts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

abbrev Ports (m m' : ℕ) (E D : Format) := Format.pair (.vec m E) (.vec m' D)

variable {m m' w p n : ℕ}
variable (q : B (m + p) → B (m' + p))
local notation "I" => entries w p n
local notation "R" => Row w p n
local notation "S" => Payload.Script m m' p w n

def emitCost (m m' w p n : ℕ) :=
  (2 ^ m + 2 ^ m') * (2 ^ (n + p) * (100 + (2 * n + p + w)) ^ 140) +
    ((Ports m m' (Row w p n) (Row w p n)).width + 34 * (Payload.Script m m' p w n).width)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-!
# Returning length declarations to a parent host

Append a query for each key after all the children's messages. The
first row of each key is a live message if present and an empty query
otherwise. A separate tag excludes zero-length declarations.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
open Coloring

variable {z n w : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan.Scatter
end

/-! # Moving old exterior spans to subintervals of new exterior spans -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring
open scoped Classical

variable {F : Type}
variable [Field F]
variable {S U : Scheme F}
variable {x : S.format.obj}
variable {y : U.format.obj}
variable {a b : Wire}
variable {G H : Diagram F a b}
variable (p : S.Presentation x G)
variable (q : U.Presentation y H)
variable {z w n : ℕ}

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

/-! # Comparing the physical span order with the logical bank order -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open Finset
open scoped Classical

namespace SpanPlan
variable {F : Type}
variable [Field F]
variable {S : Scheme F}
variable {r : S.format.obj}
variable {a b : Wire}
variable {G : Diagram F a b}
variable (p : S.Presentation r G)
variable {z w n : ℕ}

namespace Tiles
variable {p}
variable {x : Entries S.m w z n}
variable {row : Edge a b → B n}
variable {off : Edge a b → ℕ}
variable (h : Tiles p x row off)
variable (v : B S.m)

variable {V k : ℕ}
variable (hs : S.Fits r V k)

end Tiles
end SpanPlan
end OAI.LinearAlgebra.MatrixExponent.Assembly
end
