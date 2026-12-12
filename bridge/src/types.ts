export type PathStyle = 'native' | 'wsl';
export type ToolName = 'cvc5' | 'verit' | 'carcara';

export interface ToolConfig {
    command: string;
    args: string[];
    pathStyle: PathStyle;
    defaultArgs?: string[];
    // Carcara only: default RARE rules file (absolute path)
    rareFile?: string | null;
    // Carcara only: SMT solver (cvc5) for `--smt-solver`: a command without spaces, `null` to disable; unset = use the cvc5 tool
    smtSolver?: string | null;
    // Carcara only: arguments for that solver (default CARCARA_SMT_SOLVER_ARGS), no spaces inside an argument
    smtSolverArgs?: string[];
}

export interface BridgeConfig {
    port: number;
    host: string;
    allowedOrigins: string[];
    allowedHosts: string[];
    maxBodyBytes: number;
    maxConcurrent: number;
    defaultTimeoutMs: number;
    maxTimeoutMs: number;
    maxOutputBytes: number;
    tools: Partial<Record<ToolName, ToolConfig>>;
}

export class HttpError extends Error {
    status: number;
    constructor(status: number, message: string) {
        super(message);
        this.status = status;
    }
}
