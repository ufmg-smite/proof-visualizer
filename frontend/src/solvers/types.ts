export type SolverId = 'cvc5' | 'verit';
export type Backend = 'wasm' | 'bridge';

export type SolverStatus = 'unsat' | 'sat' | 'unknown' | 'timeout' | 'error';

export interface SolverRunResult {
    status: SolverStatus;
    /** Alethe text, without the leading status line. */
    proof: string | null;
    stdout: string;
    stderr: string;
    exitCode: number | null;
    durationMs: number;
    /** Set by the bridge when the tool hit its time limit. */
    timedOut?: boolean;
}

export interface ToolInfo {
    path: string;
    version: string;
}

export interface CarcaraToolInfo extends ToolInfo {
    rareFile?: string | null;
    /** The cvc5 command the bridge gives Carcara for `lia_generic` elaboration, or null. */
    smtSolver?: string | null;
}

export interface BridgeHealth {
    version: string;
    tools: { cvc5: ToolInfo | null; verit: ToolInfo | null; carcara: CarcaraToolInfo | null };
}

export interface SolveRequest {
    solver: SolverId;
    problem: string;
    args?: string[];
    timeoutMs?: number;
}

interface CarcaraBase {
    proof: string;
    problem: string;
    /** Content of a RARE rules file; without it the bundled cvc5 rules are used (by the bridge or the wasm runner). */
    rareFile?: string;
    args?: string[];
    timeoutMs?: number;
}

export type CarcaraCheckRequest = CarcaraBase;
export interface CarcaraCheckResponse {
    valid: boolean;
    holey: boolean;
    stdout: string;
    stderr: string;
    exitCode: number | null;
    durationMs: number;
    timedOut?: boolean;
}

/**
 * Bridge only: whether `lia_generic` steps were elaborated with the bridge's cvc5. `failed`: the run with the solver
 * failed and the bridge fell back to plain elaboration; `unavailable`: needed but not configured.
 */
export type SmtSolverStatus = 'unneeded' | 'unavailable' | 'used' | 'failed';

export type CarcaraElaborateRequest = CarcaraBase;
export interface CarcaraElaborateResponse {
    proof: string | null;
    smtSolver?: SmtSolverStatus | null;
    stdout: string;
    stderr: string;
    exitCode: number | null;
    durationMs: number;
    timedOut?: boolean;
}

export interface CarcaraSliceRequest extends CarcaraBase {
    from: string;
    maxDistance?: number;
    elaborate?: boolean;
}
export interface CarcaraSliceResponse {
    slicedProof: string | null;
    slicedProblem: string | null;
    elaboratedProof: string | null;
    smtSolver?: SmtSolverStatus | null;
    stdout: string;
    stderr: string;
    exitCode: number | null;
    durationMs: number;
    timedOut?: boolean;
}

export interface RunOptions {
    signal?: AbortSignal;
    timeoutMs?: number;
}
